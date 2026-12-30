import Gln.GaussianModel.Arakelov.Transfer.ExpansionMatrices

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties GaussianFoundations.Laurent RamanujanBound
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open MvPolynomial (monomial rename)
variable {τ : Scale} {U : Ruler} {𝔽 F R σ : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}
  [Fintype σ] [DecidableEq σ] {b w K d D : ℕ} (ι : Link τ U b) (ρ : Realisation τ γ 𝔽) (l : Spare ⊕ σ ↪ Site) {S : Blocks} {X : Variety Qbar} [e : Embedded X S]
  (E : Expansion σ S K) (𝔉 : Digit.Frame X d) {u : U → ℕ} {g g' : U → X.G} {h : U → S.ι → ℕ} {a a' : S.ι → ℝ} {z : U → Germ Qbar σ (E.Φ × E.ν)}
  (legs : ∀ t : ℝ, S.vol (S.units t) = t ^ card σ) [U.Allows S]

theorem exists_small {ι : Type} [Finite ι] {c : ι → ℝ} {c' : ℝ} (p : ∀ i, 0 < c i) (p' : 0 < c') (C C' : ℝ) : ∃ δ > 0, (∀ i, C * δ < c i) ∧ C' * δ < c' :=
  (eventually_mem_nhdsWithin.and ((eventually_all.2 fun i => GaussianVarieties.Transfer.Setup.small (p i) C).and (GaussianVarieties.Transfer.Setup.small p' C'))).exists

include ι legs in
theorem Ruler.Close.vol_le (c : U.Close b u g h a) (i) : S.vol (S.units (u i : ℝ)) ≤ U.w i ^ card σ := by
  rw [legs, c.unit]; gcongr; exact Nat.le_mul_of_pos_left _ ι.pos

theorem Expansion.dim_sub_le (z) {t} (unit : IsUnit t) (h : S.ι → ℕ) (r : ℕ) : letI G := X.deg (e.unit (h + (if S.moving · then r else 0)))
    dim (G.map (E.ex z w)) - dim ((X.deg (e.unit h)).map (E.ex (z * t) w)) ≤ dim G - dim (X.deg (e.unit h)) := by
  obtain ⟨x, mem, reg, one⟩ : ∃ x ∈ X.deg (e.unit (if S.moving · then r else 0)), x ∈ nonZeroDivisors X.A ∧ E.hom x = 1 :=
    ⟨_, mon_mem 0 _, Jets.mon_regular .., (E.hom_mon ..).trans (Finset.prod_eq_one (by simp +contextual [E.one]))⟩
  have ker : (E.ex (X := X) (z * t) w).ker = (E.ex z w).ker := by ext; simp [ex, jet_eq_zero, mul_left_comm z t, Ideal.unit_mul_mem_iff_mem _ unit]
  have same : E.ex z w ∘ₗ .mulRight Qbar x = E.ex z w := LinearMap.ext fun f => (E.ex_mul x f).trans (by rw [one, mul_one])
  have a := dim_map_add (X.deg (e.unit h)) (E.ex (z * t) w)
  have b := dim_map_sub (Y := (X.deg (e.unit h)).map (.mulRight Qbar x)) (Submodule.map_le_iff_le_comap.2 fun _ m => X.mul_mem m mem (unit_add ..).symm) (E.ex z w)
  rw [dim_map (.mulRight Qbar x) fun _ _ => reg.2 _, ← Submodule.map_comp, same] at b; rw [ker] at a
  linarith [dim_map_add (X.deg (e.unit h)) (E.ex z w)]

include legs in
theorem Expansion.pair_sections (hz : z ∈ E.fibre.powers U E.Φ) (c : U.Close b u g h a) (P : Place σ fun i => 𝔉.V (g (ι i))) :
    ι.Pair ρ l (fun i => (X.deg (g i)).map (E.ex (z i) _)) (ρ.legs.mat (.trans .inr l) P (ι.place σ _) fun i => E.mat 𝔉 (z (ι i)) _ _).vecMulLinear.range := by
  refine .limit (by simpa only [range_mat] using! ρ.noGain _ P (ι.place σ _) (E.adm_mat ι 𝔉 hz c)) fun ε pos => ?_
  have := ι.pos
  obtain ⟨η, p, cont⟩ := exists_continuity X Empty.elim c.pos (half_pos pos)
  obtain ⟨⟨t₀, unit, C, le⟩, C', G, digits, ge⟩ := And.intro E.le E.ge
  obtain ⟨δ, pδ, room, tiny⟩ := exists_small (fun k => div_pos (c.pos k) (Nat.cast_pos.2 ι.pos)) (show 0 < η / 2 / b by positivity) 1 1
  obtain ⟨t, pt, ht⟩ := exists_pos_mul_lt pδ (C' * card σ)
  obtain ⟨θ, pθ, hθ, lt⟩ := exists_small (fun _ : Unit => pt) pδ C 1
  let q (δ i k) := if S.moving k then U.part δ i else 0
  have paced (k) : U.HasRateOrEventuallyConst (S.moving k) (q δ · k) := .ite (.part pδ.le) pδ.le 0
  obtain ⟨α, _, x, hx, cover⟩ := E.exists_cover ι X (h := fun i => h i - q δ i) (fun k => (c.paced k).sub (paced k)) pθ
  replace room : ∀ᶠ i in U.l, q δ i ≤ h i := eventually_all.2 fun k => by
    have r := c.rate k; unfold q; split_ifs at r ⊢
    exacts [((Ruler.Rate.part pδ.le).lt (c.of_tendsto r) (by linarith [room k])).mono fun _ => le_of_lt, by simp]
  let f (a i) (p : Fin _ × (σ → Fin (U.w i))) := (if ∀ j, p.2 j < U.part t i then e.reduce (G (q δ i, p.1, GaussianVarieties.Transfer.cube _ p.2)) else 0) * x a i
  have factor (a) : ∀ᶠ i in U.l, (of fun p r => 𝔉.cov (g i) r (f a i p)) * E.mat 𝔉 (z i) _ (g i) = E.fibre.cellMat (z i * E.hom (x a i) * copy E.c) (U.part t i) _ := by
    filter_upwards [room, c.eq, show ∀ᶠ i in U.l, C' * (card σ * U.part t i + 1) < U.part δ i by by_rates; linarith] with i room eq l
    have k (p : Fin _ × (σ → Fin (U.w i))) (b : ∀ j, p.2 j < U.part t i) := ge (q δ i) p.1 (GaussianVarieties.Transfer.cube _ p.2) fun k => by
      unfold q; split_ifs; swap; rfl
      grw [← l]; gcongr; exact (Finsupp.degree_eq_sum _).trans_le (Finset.sum_le_card_nsmul _ _ _ fun j _ => (b j).le)
    refine (E.cov_mul 𝔉 fun p => X.mul_mem (g := e.unit (q δ i)) ?_ ((hx a).2 i) (by rw [← unit_add, add_tsub_cancel_of_le room, eq])).trans (funext fun p => ?_)
    · split_ifs with b; exacts [e.reduce_mem (k p b).1, zero_mem _]
    · change jet _ (z i * E.hom (ite .. * _)) = ite ..; split_ifs with b
      · congr 1; simp [(k p b).2]; ring
      · simp
  refine ⟨_, _, .iSup fun a => E.fibre.pair_cell ι ρ l (z := fun i => z i * E.hom (x a i) * copy E.c) (mul_mem (mul_mem hz (hx a).1.1)
    ⟨1, 1, Unit, inferInstance, fun _ => E.c, 1, ⟨.one, .inr rfl⟩, fun _ => ⟨E.c_mem.1, E.c_mem.2, 0, le_rfl, .const 1⟩, by simp [← Pi.one_def]⟩) pt.le, iSup_le fun a => ?_, ?_⟩
  · rw [Link.mat, ← ρ.legs.mat_congr _ _ (ι.tendsto.eventually (factor a)), ← ρ.legs.mat_mul _ P _ (c.adm_cov ι 𝔉 (f := fun i => f a (ι i)) ?_) (E.adm_mat ι 𝔉 hz c), range_mul]
    · exact LinearMap.map_le_range
    refine each_mul (x := fun i => x a (ι i)) (fun y m => ?_) (hx a).1.2
    obtain z | z := τ.𝒰.em (0 = y ·)
    · exact SumClosed.congr SumClosed.zero z
    obtain ⟨v, m⟩ := @Eventually.choice _ _ (fun i v => (v.1 = q δ (ι i) ∧ v.2.2.degree ≤ card σ * U.w (ι i)) ∧ e.reduce (G v) = y i) _ _ ((z.and m).mono fun i ⟨z, p, m⟩ =>
      ⟨(_, p.1, GaussianVarieties.Transfer.cube _ p.2), ⟨rfl, (Finsupp.degree_eq_sum _).trans_le (Finset.sum_le_card_nsmul _ _ _ fun j _ => (p.2 j).2.le)⟩, by beta_reduce at m; split_ifs at m; exacts [m, (z m).elim]⟩)
    exact SumClosed.congr ((digits.map e.reduce).germ (e := v) ((((ι.short_of_rate (.part pδ.le)).mul (card S.ι)).add (ι.short.mul _)).mono (m.mono fun i m =>
      add_le_add (m.1.1 ▸ Finset.sum_le_card_nsmul _ _ _ fun _ _ => by unfold q; split_ifs <;> simp) m.1.2))) (m.mono fun _ => And.right)
  filter_upwards [eventually_all.2 factor, cover, room, c.eq, c.big.eventually cont, c.near (half_pos p), (Ruler.Rate.part pδ.le).le (one_mul δ ▸ tiny),
    show ∀ᶠ i in U.l, C * (U.part θ i + 1) < U.part t i by by_rates; linarith [hθ ()]] with i factor cover room eq ⟨v, cont⟩ near thin fits
  refine ⟨iSup_le fun a => by rw [← factor, range_mul, ← E.range_mat 𝔉]; exact LinearMap.map_le_range, ?_⟩
  obtain ⟨r, hr⟩ := exists_add_of_le (U.part_mono (one_mul θ ▸ lt.le) i)
  have sum : h i - q δ i + q θ i + (if S.moving · then r else 0) = h i := funext fun k => by have := room k; dsimp [q] at this ⊢; split_ifs at * <;> omega
  specialize cover (q θ i)
  generalize h i - q δ i + q θ i = h' at sum cover
  have low : dim ((X.deg (e.unit h')).map (E.ex (z i * t₀) (U.w i))) ≤ dim (⨆ a, (E.fibre.cellMat (z i * E.hom (x a i) * copy E.c) (U.part t i) (U.w i)).vecMulLinear.range) :=
    dim_mono <| Submodule.map_le_iff_le_comap.2 <| cover _ (by simp +contextual [q]) fun a f m => by
      obtain ⟨f, d, rfl⟩ := (e.deg_eq _).le m
      obtain ⟨y, m, k⟩ := le (fun k => q θ i k) (U.part θ i) (by simp [q]) f d
      rw [Submodule.mem_comap]
      exact Submodule.mem_iSup_of_mem a ((Fibre.range_cellMat ..).ge ⟨y, E.fibre.cell_mono (fun _ => fits.le) m, congrArg (jet _) (by simp at k ⊢; linear_combination z i * E.hom (x a i) * k)⟩)
  have two := E.dim_sub_le (X := X) (w := U.w i) (z i) unit h' r
  rw [sum, ← eq] at two
  have x := abs_le.1 (cont Empty.elim (h i) nofun fun k => by have := near k; split_ifs at *; exacts [this.trans (by gcongr; linarith), this])
  have y := abs_le.1 (cont Empty.elim h' nofun fun k => by
    have := near k; rw [← sum, Pi.add_apply] at this; split_ifs at *; swap; exact this
    rw [c.unit, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity), hr] at thin
    push_cast at this thin; rw [abs_le] at this ⊢; constructor <;> linarith [r.cast_nonneg (α := ℝ), (U.part θ i).cast_nonneg (α := ℝ)])
  rw [← eq] at x; grw [← c.vol_le ι legs]; rw [iInf_of_empty, inf_top_eq] at x y; linarith

theorem mark_le {m : S.Mark} {n} {G : S.ι → ℕ} {Y} {s : ∀ k, Set (MvPolynomial (S.factor k).Var Qbar)}
    (high : ∀ k, ∀ f ∈ (m k).ideal (S.units n k), f.homogeneousComponent (G k) ∈ .span (s k) ⊔ GaussianVarieties.Transfer.ideal Qbar (S.factor k).eqs)
    (h : ∀ k, ∀ f ∈ s k, ∃ r p, f.IsHomogeneous r ∧ p + Pi.single k r = G ∧ ∀ y ∈ X.deg (e.unit p), y * e.reduce (rename (Sigma.mk k) f) ∈ Y) : X.deg (e.unit G) ⊓ mark X m n ≤ Y := by
  let π := MvPolynomial.weightedHomogeneousComponent (R := Qbar) (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) (G ·)
  let I : Ideal (S.Poly Qbar) := ⟨⟨⟨{x | ∀ y, e.reduce (π (y * x)) ∈ Y}, fun a b y => by simpa [mul_add] using add_mem (a y) (b y)⟩, by simp⟩, fun c _ h y => by simpa [mul_assoc] using h (y * c)⟩
  have out {x} (h : x ∈ I) (m : x ∈ S.forms Qbar (G ·)) : e.reduce x ∈ Y := by simpa [π, MvPolynomial.weightedHomogeneousComponent_of_mem m] using h 1
  have into {k r} {f : MvPolynomial (S.factor k).Var Qbar} (hom : f.IsHomogeneous r)
      (h : ∀ m, (blockDegree₃ · m) + Pi.single k r = G → monomial m 1 * rename (Sigma.mk k) f ∈ S.forms Qbar (G ·) → e.reduce (monomial m 1 * rename (Sigma.mk k) f) ∈ Y) : rename (Sigma.mk k) f ∈ I := fun y => by
    induction y using MvPolynomial.induction_on' with
    | add _ _ a b => simpa [add_mul] using add_mem a b
    | monomial m c =>
      have := MvPolynomial.IsWeightedHomogeneous.mul (monomial_mem_forms (m := m) 1 fun _ => rfl) (S.aeval_mem_forms (A := Qbar) hom)
      erw [← MvPolynomial.rename_eq_aeval] at this
      rw [← mul_one c, ← smul_eq_mul c, map_smul, smul_mul_assoc, map_smul, map_smul, MvPolynomial.weightedHomogeneousComponent_of_mem this]
      split_ifs with x
      exacts [Y.smul_mem _ (h m (funext fun j => by have := congr($x j); simp [Pi.single_apply] at this ⊢; split_ifs at * <;> omega) (x ▸ this)), by simp]
  rintro _ ⟨d, mem⟩
  obtain ⟨x, d', rfl⟩ := (e.deg_eq _).le d
  obtain ⟨x', mem, eq⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).1 mem
  have zero (k) : GaussianVarieties.Transfer.ideal Qbar (S.factor k).eqs ≤ I.comap (rename (Sigma.mk k)) := Ideal.span_le.2 <| Set.image_subset_iff.2 fun f m =>
    ((S.factor k).homogeneous m).elim fun _ h => into (h.map _) fun _ _ _ => by rw [map_mul, Jets.reduce_rename, Jets.aeval_ideal (Ideal.subset_span ⟨f, m, rfl⟩)]; simp
  have all : m.ideal (S.units n) ≤ I := iSup_le fun k => Ideal.map_le_iff_le_comap.2 fun f m => f.sum_homogeneousComponent ▸ sum_mem fun r _ =>
    into (f.homogeneousComponent_isHomogeneous r) fun v deg => out <| by
      have := high k _ (Ideal.mul_mem_left _ (monomial (v.split k) 1) m)
      rw [← deg, Pi.add_apply, Pi.single_eq_same, GaussianVarieties.Transfer.component_mul (MvPolynomial.isHomogeneous_monomial _ (by simp [Finsupp.degree_eq_sum, Finsupp.split_apply, affineChart_bdeg_apply]))] at this
      refine I.mem_of_dvd ?_ (sup_le (Ideal.span_le.2 fun f m => ?_) (zero k) this)
      · rw [map_mul, GaussianVarieties.Transfer.monomial_sigma v]; exact mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun k => rename (Sigma.mk k) (monomial (v.split k) (1 : Qbar))) (by simp)) _
      obtain ⟨r, p, hom, sum, h⟩ := h k f m
      exact into hom fun m deg _ => map_mul e.reduce .. ▸ h _ (e.reduce_mem (monomial_mem_forms _ fun k => congrArg _ congr($(add_right_cancel (deg.trans sum.symm)) k)))
  refine out ((I.sub_mem_iff_right (all ‹_›)).1 (Ideal.span_le.2 (Set.iUnion_subset fun k => Set.image_subset_iff.2 fun f m => ?_) (e.reduce_eq_zero.1 (by simp [eq])))) d'
  simpa only [Ideal.mem_comap, MvPolynomial.rename_eq_aeval, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap] using! zero k (Ideal.subset_span ⟨f, m, rfl⟩)

theorem Ruler.Close.unit_eq (c : U.Close b u g h a) (i) : u (ι i) = τ.N i := Nat.eq_of_mul_eq_mul_left ι.pos ((c.unit _).symm.trans (ι.eq i))

include legs in
theorem Expansion.pair_mark (hz : z ∈ E.fibre.powers U E.Φ) (c : U.Close b u g h a) (c' : U.Close b u g' (fun i => D • S.units (u i) + h i) a') {m : S.Mark} {G : ∀ k, Finset _}
    (high : ∀ k, IsHigh (m k) (S.moving k) (G k) D) (simple : ∀ k, ∀ f ∈ G k, E.map (rename (Sigma.mk k) f) ∈ E.fibre.simple E.Φ (S.moving k))
    (P : Place σ fun i => 𝔉.V (g (ι i))) (Q : Place σ fun i => 𝔉.V (g' (ι i))) {Z} (ge : spanned ρ.legs (.trans .inr l) P Q m ≤ Z)
    (le : size Z ≤ share (card σ) fun i => (X.deg (g' (ι i)) ⊓ mark X m (u (ι i))).map (E.ex (z (ι i)) (U.w (ι i)))) :
    ι.Pair ρ l (fun i => (X.deg (g' i) ⊓ mark X m (u i)).map (E.ex (z i) _)) (Z.map (ρ.legs.mat (.trans .inr l) Q (ι.place σ _) fun i => E.mat 𝔉 (z (ι i)) _ _).vecMulLinear) := by
  refine .limit (((le_add_of_nonneg_left realModuleDim_nonneg).trans (realModuleDim_inf_ker_add_map _ Z).le).trans le) fun ε pos => ?_
  obtain ⟨η, p, cont⟩ := exists_continuity X (fun _ : Unit => m) c'.pos (half_pos pos)
  choose m' near δ pδ s hs all using fun k => high k η p
  replace all := c.big.eventually (eventually_all.2 all)
  obtain ⟨θ, pθ, room, -⟩ := exists_small (fun k => div_pos (c.pos k) (Nat.cast_pos.2 ι.pos)) p 1 1
  let n (k i) := if S.moving k then ⌈δ k * u i⌉₊ else 1
  let f (a : Σ k, s k) (i) := e.reduce (rename (Sigma.mk a.1) (a.2.1 ^ n a.1 i))
  let r (a : Σ k, s k) (i) : S.ι → ℕ := Pi.single a.1 (a.2.1.totalDegree * n a.1 i)
  have hom (a : Σ k, s k) (i) : (a.2.1 ^ n a.1 i).IsHomogeneous (a.2.1.totalDegree * n a.1 i) := .pow ((hs _ _ a.2.2).2.elim fun _ h =>
    (eq_or_ne a.2.1 0).elim (· ▸ MvPolynomial.isHomogeneous_zero ..) fun n => h.totalDegree n ▸ h) _
  choose α _ x hx cover using fun a => E.exists_cover ι X (h := fun i => D • S.units (u i) - r a i) (fun k => by
    obtain rfl | ne := eq_or_ne k a.1
    · simpa only [r, Pi.sub_apply, Pi.single_eq_same] using! ((c.units _).mul D).sub ((c.ceil (pδ a.1).le _).mul a.2.1.totalDegree)
    · simpa [r, ne] using (c.units k).mul D) pθ
  have term (a j) : x a j * f a ∈ E.terms ι X := mul_mem (hx a j).1 <| by
    simp only [f, map_pow]
    exact E.pow_mem_terms ι (by rw [hom_reduce]; exact (Submonoid.closure_le (s := SetLike.coe (G a.1)) (S := .comap (E.map.comp (rename (Sigma.mk a.1))) (E.fibre.simple E.Φ (S.moving a.1)))).2 (simple a.1) (hs _ _ a.2.2).1) (c.ceil (pδ _).le _)
      (.inr ((c.big.eventually_gt_atTop 0).mono fun i _ => by have := pδ a.1; unfold n; split_ifs <;> positivity))
  have sum (a) : ∀ᶠ i in U.l, D • S.units (u i) - r a i + r a i = D • S.units (u i) := all.mono fun i h => tsub_add_cancel_of_le fun k => by
    obtain rfl | ne := eq_or_ne k a.1
    exacts [by simpa only [r, Pi.single_eq_same] using! (h _).1 _ a.2.2, by simp [r, ne]]
  have mem (a j) : ∀ᶠ i in U.l, x a j i * f a i ∈ X.deg (g' i - g i) ∧ x a j i * f a i ∈ mark X m (u i) := by
    filter_upwards [all, sum a, c.eq, c'.eq] with i all sum p q
    refine ⟨X.mul_mem ((hx a j).2 i) (h := e.unit (r a i)) (e.reduce_mem ?_) (by rw [← unit_add, sum, p, q, unit_add, add_sub_cancel_right]),
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem a.1 (Ideal.mem_map_of_mem _ ((all _).2.1 (Ideal.subset_span ⟨_, a.2.2, rfl⟩)))))⟩
    rw [MvPolynomial.rename_eq_aeval]; convert! S.aeval_mem_forms (A := Qbar) (hom a i) using 2; ext; simp [r, Pi.single_apply]
  refine ⟨_, _, .iSup fun a => .iSup fun j => E.pair_sections ι ρ l 𝔉 legs (z := fun i => z i * E.hom (x a j i * f a i)) (mul_mem hz (term a j).1) c P, iSup₂_le fun a j => ?_, ?_⟩
  · replace mem := ι.tendsto.eventually (mem a j)
    rw [← E.mat_mul ι ρ 𝔉 hz c c' (f := fun i => x a j (ι i) * f a (ι i)) (term a j).2 (mem.mono fun _ => And.left) _ P Q, range_mul]
    simp only [c.unit_eq] at mem
    exact Submodule.map_mono (iSup_le_iff.1 (iSup₂_le_iff.1 ge (fun i => x a j (ι i) * f a (ι i)) (term a j).2) mem)
  filter_upwards [all, eventually_all.2 fun a => ((sum a).and (cover a)).and (eventually_all.2 (mem a)), c.eq, c'.eq, c.big.eventually cont, c'.near p,
    eventually_all.2 fun k => eventually_imp_distrib_left.2 fun m : S.moving k => (Ruler.Rate.part pθ.le).lt (c.of_tendsto (by simpa [m] using c.rate k)) (one_mul θ ▸ room k)]
    with i all k eq eq' ⟨v, cont⟩ close room
  refine ⟨iSup₂_le fun a j => Submodule.map_le_iff_le_comap.2 fun y m => ⟨_, ⟨X.mul_mem m ((k a).2 j).1 (by simp), Ideal.mul_mem_left _ _ ((k a).2 j).2⟩, E.ex_mul ..⟩, ?_⟩
  have low : dim ((X.deg (g' i) ⊓ mark X m' (u i)).map (E.ex (z i) (U.w i))) ≤ dim (⨆ a, ⨆ j, (X.deg (g i)).map (E.ex (z i * E.hom (x a j i * f a i)) (U.w i))) ∧
      X.deg (g' i) ⊓ mark X m' (u i) ≤ X.deg (g' i) ⊓ mark X m (u i) := by
    refine (le_inf_iff.1 ?_).imp (dim_mono <| Submodule.map_le_iff_le_comap.2 ·) (le_inf inf_le_left)
    refine eq' ▸ mark_le (fun k => (all k).2.2 _ le_self_add) fun j => Set.forall_mem_image.2 fun y m => ?_
    obtain ⟨⟨sum, cover⟩, mem⟩ := k ⟨j, y, m⟩
    refine ⟨_, _, hom ⟨j, y, m⟩ i, (add_right_comm ..).trans congr($sum + h i), fun _ d =>
      Submodule.mem_comap (f := .mulRight Qbar (f ⟨j, y, m⟩ i)).1 (cover _ _ (room · · |>.le) (fun t v d => ?_) d)⟩
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc]
    exact ⟨Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem t ⟨v, eq ▸ d, (E.ex_mul ..).symm⟩), Ideal.mul_mem_left _ _ (mem t).2⟩
  have x := abs_le.1 (cont (fun _ => m) _ (fun _ => GaussianVarieties.Transfer.near_self m p) close)
  have y := abs_le.1 (cont (fun _ => m') _ (fun _ => near) close)
  rw [iInf_const, ← eq'] at x y
  grw [← c.vol_le ι legs]; linarith [dim_map_sub low.2 (E.ex (z i) (U.w i)), low.1]

end Arakelov.Transfer
