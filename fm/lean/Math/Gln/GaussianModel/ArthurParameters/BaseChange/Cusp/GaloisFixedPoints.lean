import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ArchimedeanHeights
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RationalLattice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable {F : Type} [Field F] [NumberField F] [Algebra E F] [IsGalois E F] (σ : C'.Embedding C) {g : G.points 𝔸[F]}

omit [IsGalois E F] [NumberField E] in
theorem aut_aut (s t : Gal(F/E)) (x) : adeleMap (s : F →+* F) (adeleMap (t : F →+* F) x) = adeleMap (s * t : Gal(F/E)) x := adeleMap_comp ..

omit [IsGalois E F] in
theorem aut_base (s : Gal(F/E)) (x) : adeleMap (s : F →+* F) (adeleMap (algebraMap E F) x) = adeleMap (algebraMap E F) x :=
  (adeleMap_comp ..).trans congr(adeleMap $(RingHom.ext s.commutes) x)

theorem exists_crown (h : ∀ s : Gal(F/E), ∃ q ∈ crown _ G σ, g * q = twist G s g) : ∃ x, extend G E F x * g ∈ crown _ G σ := by
  obtain ⟨f, zero, big⟩ := exists_big G σ g
  let A := ⨅ s : Gal(F/E), (adeleMap (s : F →+* F)).eqLocus (.id _)
  let H := ⨅ s : Gal(F/E), (twist G s).eqLocus (.id _)
  have fix {e} (m : e ∈ A) (i : IsIdempotentElem e) (s : Gal(F/E)) (u) : twist G s (piece G e u) = piece G e (twist G s u) :=
    (map_piece i _ u).trans congr(piece G $(Subring.mem_iInf.1 m s) _)
  suffices 0 ∈ good G σ H A (fun e m i u k => Subgroup.mem_iInf.2 fun s => (fix m i s u).trans (congrArg _ (Subgroup.mem_iInf.1 k s))) g by
    obtain ⟨-, -, u, m, q⟩ := this
    obtain ⟨x, rfl⟩ := Norms.descend G (Subgroup.mem_iInf.1 m)
    exact ⟨x, Set.mem_of_eq_of_mem (Subtype.ext (Units.ext (by rw [sub_zero, coe_piece .one]; simp))) q⟩
  have lift (s : Gal(F/E)) (w) : twist G s (weyl G w) = weyl G w := Subtype.ext (G.map_lift _ _)
  have turn (s : Gal(F/E)) {e u w} (i : IsIdempotentElem e) (m : piece G e (u * (weyl G w * g)) ∈ crown _ G σ) :
      piece G (adeleMap (s : F →+* F) e) (twist G s u * (weyl G w * g)) ∈ crown _ G σ := by
    obtain ⟨q, hq, o⟩ := h s
    have := Subgroup.mem_comap.1 ((sup_le (fun _ m => Subgroup.mem_comap.2 (Subgroup.mem_sup_left (map_mem_horo _ m)))
      fun _ ⟨z, o⟩ => Subgroup.mem_comap.2 (by rw [← o, twist, map_toral]; exact toral_mem_crown G σ _) : crown _ G σ ≤ (crown _ G σ).comap (twist G s)) m)
    rwa [twist, map_piece i, ← twist, map_mul (twist G s), map_mul (twist G s), ← o, lift,
      ← mul_assoc _ g, ← mul_assoc _ _ q, map_mul _ _ q, mul_mem_cancel_right (Subgroup.mem_comap.1 (piece_crown (i.map _) hq))] at this
  rw [← show ∏ w, ∏ s : Gal(F/E), adeleMap (s : F →+* F) (f w) = 0 by rw [Finset.prod_comm]; simp [← map_prod, zero]]
  refine prod_mem fun w _ => ?_
  have m : ∏ s : Gal(F/E), adeleMap (s : F →+* F) (f w) ∈ A := Subring.mem_iInf.2 fun s => (map_prod _ _ _).trans (Fintype.prod_equiv (.mulLeft s) _ _ fun t => aut_aut s t _)
  obtain ⟨-, i, u, hu, q⟩ : ∏ s : Gal(F/E), adeleMap (s : F →+* F) (f w) ∈ good G σ (rad _ G (-face σ)) ⊤ (fun _ _ h _ => piece_rad h) (weyl G w * g) := by
    obtain ⟨-, i, u, hu, q⟩ := big w
    exact prod_mem fun s _ => ⟨trivial, i.map _, twist G s u, map_rad G _ hu, by simpa only [map_sub, map_one] using turn s i.one_sub q⟩
  generalize ∏ s : Gal(F/E), adeleMap (s : F →+* F) (f w) = e at *
  have m' := sub_mem (one_mem A) m
  have i' := i.one_sub
  refine ⟨m, i, piece G (1 - e) u * weyl G w, mul_mem (Subgroup.mem_iInf.2 fun s => (fix m' i' s u).trans (mul_inv_eq_one.1 (Subtype.ext (G.eq_one_of_mem (face σ) ?_ ?_))))
    (Subgroup.mem_iInf.2 (lift · w)), by rwa [mul_assoc, map_mul, piece_piece i' i', i'.eq, ← map_mul]⟩
  · exact Subgroup.mem_subgroupOf.1 (mul_mem (piece_rad i' (u := twist G s u) (map_rad G _ hu)) (inv_mem (piece_rad i' hu)))
  have := crown_le G σ (mul_mem (turn s i' q) (inv_mem q))
  rw [show adeleMap (s : F →+* F) (1 - e) = 1 - e from Subring.mem_iInf.1 m' s, map_mul, map_mul _ u, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
  exact Subgroup.mem_subgroupOf.1 this

variable (E) in
def Comes (H : Subgroup (G.points 𝔸[F])) : Prop := ∀ g ∈ H, (∀ s : Gal(F/E), spin G s g = g) → ∃ h, (extend G E F h : G.Space F) = g

omit [IsGalois E F] in
variable {G} in
theorem Comes.step {H h γ} (c : Comes E G H) (fix : ∀ s : Gal(F/E), spin G s g = g) (p : γ ∈ G.rational F) (m : extend G E F h * g * γ ∈ H) :
    ∃ h, (extend G E F h : G.Space F) = g := by
  have e : (↑(extend G E F h * g * γ) : G.Space F) = extend G E F h • (g : G.Space F) := QuotientGroup.mk_mul_of_mem _ p
  obtain ⟨x, o⟩ := c _ m fun s => by rw [e, spin_smul, fix, twist_extend]
  exact ⟨h⁻¹ * x, by simpa [e] using congrArg ((extend G E F h)⁻¹ • · : G.Space F → G.Space F) o⟩

theorem comes_rad {θ : Gal(F/E)} (gen : ∀ s, ∃ k : ℕ, θ ^ k = s) (ν) : Comes E G (rad 𝔸[F] G ν) := fun u m fix => by
  have one := G.mem_rational.1 (one_mem (G.rational F))
  obtain ⟨v, hv, γ, hγ, e⟩ := G.exists_fixed_mul ν (aut_base θ) (F := ⟨fun _ => (algebraMap F 𝔸[F]).range.toAddSubgroup, Subring.mul_mem _⟩)
    (fun _ _ => (adeleMap_mem_range _).2) (fun _ c (h : _ ∈ (algebraMap F 𝔸[F]).range) => by
      have (s : Gal(F/E)) : adeleMap (s : F →+* F) c - c ∈ (algebraMap F 𝔸[F]).range := by
        obtain ⟨k, rfl⟩ := gen s
        induction k with
        | zero => exact ⟨0, (map_zero _).trans (sub_eq_zero.2 (adeleMap_id c)).symm⟩
        | succ k ih => simpa only [map_sub, aut_aut, sub_add_sub_cancel, pow_succ'] using add_mem ((adeleMap_mem_range (θ : F →+* F)).2 ih) h
      refine ⟨algebraMap E _ (Fintype.card Gal(F/E))⁻¹ * addMap (Algebra.trace E F).toAddMonoidHom c, Set.mem_of_eq_of_mem ?_
        (Subring.mul_mem _ ⟨-(Fintype.card Gal(F/E) : F)⁻¹, rfl⟩ (sum_mem (t := .univ) fun s _ => this s))⟩
      have : algebraMap F 𝔸[F] (Fintype.card Gal(F/E))⁻¹ * Fintype.card Gal(F/E) = 1 := by rw [← map_natCast (algebraMap F 𝔸[F]), ← map_mul]; simp
      rw [map_mul, adeleMap_trace, adeleMap_algebraMap, map_inv₀ (algebraMap E F), map_natCast (algebraMap E F), Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, map_neg]
      linear_combination -c * this) (Subgroup.mem_subgroupOf.1 m)
    ⟨G.points_le_scheme (u⁻¹ * twist G θ u).2, fun a b => Subring.sub_mem _ (G.mem_rational.1 (QuotientGroup.eq.1 (fix θ).symm) a b) (one a b)⟩
  refine ⟨⟨v, G.U_le_points _ hv⟩, QuotientGroup.eq.2 (G.mem_rational.2 fun a b => Set.mem_of_eq_of_mem ?_ (Subring.add_mem _ (hγ.2 a b) (one a b)))⟩
  exact congr($(inv_mul_eq_of_eq_mul e) a b).trans (sub_add_cancel ..).symm

theorem mem_rad_of_levi [(G.levi σ).Generates R] {g} (m : g ∈ horo R G σ) (x) :
    (ofLevi G σ x⁻¹).1 * g * (ofLevi G σ ((toLevi R G σ ⟨g, m⟩)⁻¹ * x)).1 ∈ rad R G (face σ) := by
  have := (toLevi_eq_one (ρ := ofLevi G σ x⁻¹ * ⟨g, m⟩ * ofLevi G σ ((toLevi R G σ ⟨g, m⟩)⁻¹ * x))).1
  rw [MonoidHom.map_mul (toLevi R G σ), MonoidHom.map_mul (toLevi R G σ), toLevi_ofLevi, toLevi_ofLevi, Subgroup.coe_mul, Subgroup.coe_mul] at this
  exact this (by rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel])

theorem map_ofLevi (f : R →+* S) (x) : G.mapPoints f (ofLevi G σ x).1 = (ofLevi G σ ((G.levi σ).mapPoints f x)).1 := rfl

omit [IsGalois E F] in
theorem comes_horo {θ : Gal(F/E)} (c : Comes E G (rad 𝔸[F] G (face σ))) (h : ∀ ω, spin (G.levi σ) θ ω = ω → ∃ g, ↑(extend (G.levi σ) E F g) = ω) :
    Comes E G (horo 𝔸[F] G σ) := fun g m fix => by
  obtain ⟨x, e⟩ := h (toLevi _ G σ ⟨g, m⟩) <| by
    rw [spin_mk, QuotientGroup.eq, show twist _ θ (toLevi _ G σ ⟨g, m⟩) = toLevi _ G σ ⟨twist G θ g, map_mem_horo _ m⟩ from Subtype.ext (Units.ext (map_block G σ _ _)),
      ← map_inv, ← map_mul]
    exact (isSplit F G σ).map_mem _ (Subgroup.mem_subgroupOf.2 (QuotientGroup.eq.1 (fix θ)))
  refine c.step (h := (ofLevi G σ x⁻¹).1) (γ := (ofLevi G σ ((toLevi _ G σ ⟨g, m⟩)⁻¹ * extend _ E F x)).1) fix
    (by rw [mem_rational, coe_ofLevi]; exact (mem_rational _).1 (QuotientGroup.eq.1 e.symm)) ?_
  rw [extend, map_ofLevi, ← extend]
  rw [map_inv (extend (G.levi σ) E F)]
  exact mem_rad_of_levi G σ m _

theorem exists_fixed_idele {t : 𝔸[F]} (h : ∀ s : Gal(F/E), ∃ ξ : Fˣ, t * algebraMap F _ ξ = adeleMap (s : F →+* F) t) :
    ∃ a : Fˣ, ∃ y, adeleMap (algebraMap E F) y = t * algebraMap F _ a := by
  choose ξ h using h
  obtain ⟨b, ne⟩ : ∃ b, ∑ s : Gal(F/E), ξ s * s b ≠ 0 := by
    by_contra! no
    exact (ξ 1).ne_zero (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom F F).comp (fun s : Gal(F/E) => (s : F →* F))
      fun _ _ e => AlgEquiv.ext fun x => congr($e x)) (ξ ·) (funext (by simpa)) 1)
  exact ⟨.mk0 _ ne, _, (adeleMap_trace E (t * algebraMap F _ b)).trans (by simp [← h, Finset.mul_sum, mul_assoc])⟩

theorem comes_crown {i} (c : Comes E G (horo 𝔸[F] G (node C i))) : Comes E G (crown 𝔸[F] G (node C i)) := fun g m fix => by
  have p := crown_le G _ m
  obtain ⟨ρ, hρ, _, ⟨z, rfl⟩, e⟩ := exists_mul_of_conj (Set.forall_mem_range.2 fun z _ => conj_mem_horo (toral_mem G _ z)) m
  obtain ⟨a, y, o⟩ := exists_fixed_idele (E := E) (t := (z i).1) fun s => by
    obtain ⟨τ, hτ, ξ, f⟩ := exists_mul_toral_eq_of_mem_rationalParabolic (Subgroup.mem_inf.2 ⟨QuotientGroup.eq.1 (fix s).symm,
      (par _ G _).mul_mem (inv_mem p) (y := twist G s g) (map_par G _ p)⟩)
    have : toral G (z * (GaussianFoundations.Ideles.diag <| ξ ·) * (Units.map (adeleMap (s : F →+* F) : 𝔸[F] →* 𝔸[F]) <| z ·)⁻¹) ∈ horo _ G (node C i) := by
      refine Set.mem_of_eq_of_mem ?_ (mul_mem (mul_mem (conj_mem_horo (toral_mem G _ z) (inv_mem hτ)) (inv_mem hρ)) (map_mem_horo (adeleMap (s : F →+* F)) hρ))
      rw [map_mul, map_mul, map_inv, eq_inv_mul_of_mul_eq f, ← e, twist, map_mul, map_toral]; group
    exact ⟨ξ i, congrArg Units.val (mul_inv_eq_one.1 ((toral_mem_horo G).1 this))⟩
  obtain ⟨x, f⟩ := Norms.descend (E := E) G (g := toral G fun _ => z i * GaussianFoundations.Ideles.diag a) fun s => (map_toral G _ _).trans <|
    congrArg _ (funext fun _ => Units.ext (o ▸ aut_base s y : adeleMap (s : F →+* F) (z i * algebraMap F _ a) = z i * algebraMap F _ a))
  refine c.step (h := x⁻¹) fix (Subgroup.mem_inf.1 (toral_mem_rationalParabolic G (node C i) fun _ => a)).1 (Set.mem_of_eq_of_mem ?_
    (mul_mem (conj_mem_horo (toral_mem G _ (fun _ => z i * GaussianFoundations.Ideles.diag a)⁻¹) hρ)
      ((toral_mem_horo G (z := (fun _ => z i * GaussianFoundations.Ideles.diag a)⁻¹ * (z * fun _ => GaussianFoundations.Ideles.diag a))).2 (inv_mul_cancel _))))
  rw [map_mul, map_mul, map_inv, map_inv, f, ← e]; group

theorem comes_deep {i} (c : Comes E G (crown 𝔸[F] G (node C i))) (d : Deep G i 1 g) (fix : ∀ s : Gal(F/E), spin G s g = g) :
    ∃ h, (extend G E F h : G.Space F) = g := by
  obtain ⟨x, m⟩ := exists_crown (E := E) G (node C i) (g := g) fun s => by
    obtain ⟨γ, m, e⟩ := d.mem (g' := twist G s g) (fix s).symm (by rw [twist, alt_map]; simp)
    obtain ⟨ρ, k, z, rfl⟩ := exists_mul_toral_eq_of_mem_rationalParabolic m
    exact ⟨_, mul_mem (Subgroup.mem_sup_left k) (toral_mem_crown G _ _), e⟩
  exact c.step fix (one_mem _) (h := x) (by rwa [mul_one])

theorem exists_finite_orbits {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] {Λ : Subgroup A} [DiscreteTopology Λ] {θ : A →* A}
    (c : Continuous θ) {t : A ⧸ Λ → A ⧸ Λ} (e : ∀ g : A, t g = θ g) {Z W} (k : IsCompact Z) (hW : W ∈ 𝓝 1) :
    ∃ s : Finset (A ⧸ Λ), ∀ ω ∈ Z, t ω = ω → ∃ x ∈ s, ∃ z ∈ W, θ z = z ∧ z • x = ω := by
  have : IsClosed (Λ : Set A) := Subgroup.isClosed_of_discreteTopology
  have ct : Continuous t := (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.2 ((QuotientGroup.continuous_mk.comp c).congr fun g => (e g).symm)
  obtain ⟨V, hV, one⟩ := (mem_nhds_subtype (Λ : Set A) (1 : Λ) _).1 ((isOpen_discrete {(1 : Λ)}).mem_nhds rfl)
  obtain ⟨s, sub, cov⟩ := (k.inter_right (isClosed_fixedPoints ct)).elim_nhds_subcover
    (fun x => (↑) '' {g : A | g * x.out⁻¹ ∈ W ∧ g⁻¹ * θ g * (x.out⁻¹ * θ x.out)⁻¹ ∈ V}) fun x _ => by
      nth_rw 1 [← x.out_eq']
      exact QuotientGroup.isOpenMap_coe.image_mem_nhds (inter_mem ((continuous_mul_const x.out⁻¹).tendsto' _ 1 (by simp) hW)
        (Continuous.tendsto' (f := fun g => g⁻¹ * θ g * (x.out⁻¹ * θ x.out)⁻¹) (by fun_prop) x.out 1 (mul_inv_cancel _) hV))
  refine ⟨s, fun ω m fix => ?_⟩
  obtain ⟨x, hx, g, ⟨p, q⟩, rfl⟩ := Set.mem_iUnion₂.1 (cov ⟨m, fix⟩)
  have := congrArg Subtype.val (@one ⟨_, mul_mem (QuotientGroup.eq.1 (fix.symm.trans (e g)))
    (inv_mem (QuotientGroup.eq.1 (.trans (by simpa using (sub x hx).2.eq.symm) (e x.out) : ↑x.out = _)))⟩ q)
  refine ⟨x, hx, _, p, ?_, by rw [← MulAction.Quotient.mk_smul_out]; simp⟩
  simpa [mul_assoc] using congr(g * $this * x.out⁻¹)

end ArthurParameters.Change.Cusp
