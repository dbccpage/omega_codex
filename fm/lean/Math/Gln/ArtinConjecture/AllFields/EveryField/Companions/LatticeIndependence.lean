import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Isogeny
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.LatticeIndependence
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC Iwasawa
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An.Two.Aux (diagonalIdeal elt hom_eq map_mc map_edge tw_alg tw_of)
open scoped An
variable {p : ℕ} [Fact p.Prime] {R ν G : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {t : Bool}

section
variable {E₀ E : Edge p G} {d : G →* Multiplicative ℤ_[p]} (hd : ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd) (m : An.Two.Maps E R d)

theorem map_alg (h : E₀.IsHom E (.id _)) (a : Iwasawa R G) : Edge.map h (.id R) (algebraMap _ _ a) = algebraMap _ _ a := by rw [(Edge.extends_map _ h).eq]; simp

theorem local_tw : IsLocalHom (An.Two.Aux.tw R d) := .of_surjective _ (An.Two.Aux.tw_bij R d).2

include hd

theorem exists_two (h : E₀.IsHom E (.id _)) (m₀ : An.Two.Maps E₀ R d) (θ) : ∃ θ', m.mc θ' = m₀.mc θ ∧ m.edge θ' = Edge.map h (.id _) (m₀.edge θ) := by
  have le : diagonalIdeal E₀ R ≤ diagonalIdeal E R := sup_le_sup_left (augIdeal_le.2 fun g k => augIdeal_le.1 (le_refl (augIdeal R⟦X⟧ {g | g ∈ E.D ∧ E.ℓ g = 1})) g ⟨h.1 g k.1, (h.2 g k.1).2 k.2⟩) _
  obtain ⟨φ, e⟩ : ∃ φ : An.Two E₀ R →+* An.Two E R, ∀ a, φ (An.Two.of E₀ R a) = An.Two.of E R a :=
    Bdry.exists_lift (I := diagonalIdeal E₀ R) (T := elt E₀ R) (Bdry.ideal (diagonalIdeal E R) (elt E R)) (algebraMap (𝕀 R G) _) (Ideal.map_mono le) (by
      have u := ((Bdry.isUnit_T (E₀.I R) (E₀.T R)).map (Edge.map h (.id R))).map m.here
      rw [map_alg, m.here_of, Edge.T, map_sub, map_one, mapCoeff_of] at u
      rw [map_mul]; exact (IsUnit.mul_iff.1 ((congrArg IsUnit (map_mul _ _ _)).mp (Bdry.isUnit_T (diagonalIdeal E R) (elt E R)))).1.mul u)
  exact ⟨φ θ, hom_eq (T := elt E₀ R) ((Ideal.map_mono le).trans (map_mc R hd)) (m.mc.comp φ) m₀.mc (fun a => (congrArg m.mc (e a)).trans (m.mc_of _)) m₀.mc_of θ,
    hom_eq (T := elt E₀ R) ((Ideal.map_mono le).trans (map_edge E R).le) (m.edge.comp φ) ((Edge.map h (.id _)).comp m₀.edge) (fun a => (congrArg m.edge (e a)).trans (m.edge_of _))
      (fun a => (congrArg (Edge.map h (.id _)) (m₀.edge_of a)).trans (map_alg h _)) θ⟩

theorem local_here (top : E.D = ⊤) : IsLocalHom (m.mc.comp m.here) := by
  have : E.𝕀 R ≤ (maximalIdeal _).comap (m.mc.comp m.here) := Ideal.map_le_iff_le_comap.2 fun a h => by
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.comp_apply, m.here_of, m.mc_of]
    exact map_mc R hd (Ideal.mem_map_of_mem ((inc R G).comp (An.Two.Aux.tw R d)) ((An.Two.Aux.map_I E R).le (Ideal.mem_map_of_mem _ h)))
  exact ⟨fun a u => (E.isUnit_iff top).2 fun h => this h u⟩
end

theorem form_map {G A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] {f : A →+* A'} {g : A' →+* A''} (h : A →+* A'') (e : ∀ a, g (f a) = h a) (c : Form G ν A) :
    (c.map f).map g = c.map h := Finsupp.ext fun _ => e _

variable [h7 : Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K} {X S T Q : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R} {x x' : MatRep F.G ν R}

theorem agree (r r' : Retr 𝒯 X T) (w) (m : w ∈ X.set) (g : F.G) (d : g.1 ∈ w.D) : r.φ (T.toCl g) = r'.φ (T.toCl g) := by
  by_cases k : w ∈ (B.place u.emb).prime F.G
  swap; · rw [r.away.1 w ⟨m, k⟩ g d, r'.away.1 w ⟨m, k⟩ g d]
  obtain ⟨σ, rfl⟩ : ∃ σ : F.G, σ.1 • B.place u.emb = w := by first | exact k | exact k.elim fun σ h => ⟨⟨σ, h.1⟩, by simp [h.2]⟩
  obtain ⟨s, e⟩ := B.mem_D.1 (Place.mem_D_smul.1 d)
  obtain ⟨s, e⟩ : ∃ s, B.loc F.K u.emb s = σ⁻¹ * g * σ := ⟨⟨s, (B.fixingSubgroup_fld F.K u.emb).ge (show B.dec u.emb s ∈ F.G by rw [e]; exact (σ⁻¹ * g * σ).2)⟩, Subtype.ext e⟩
  have := (r.here s).trans (r'.here s).symm
  rw [e] at this; simpa only [map_mul, map_inv, inv_mul_cancel_comm] using this

theorem agree_ker (le : Q ≤ S) (r r' : TameUnramifiedRetraction 𝒯 X S T) (g) (m : g ∈ tameKer X.set Q.set T) : r.1.φ g = r'.1.φ g := by
  simp only [tameKer, Subgroup.mem_iInf] at m
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) 𝒯.G
  refine e.injective (Multiplicative.toAdd.injective (funext fun i => ?_))
  let l : 𝒯.G →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun g => .ofAdd ((e g).toAdd i)) (by simp), continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp (map_continuous e)))⟩
  have z {g} (h : r.1.φ g = r'.1.φ g) : (l.comp r.1.φ / l.comp r'.1.φ) g = 1 := div_eq_one.2 (congrArg l h)
  refine congrArg Multiplicative.toAdd (div_eq_one.1 (m (l.comp r.1.φ / l.comp r'.1.φ) ⟨fun w m g d => z (agree _ _ w m g d), fun w m g d => z ?_⟩))
  by_cases k : w ∈ pPlaces p
  exacts [agree _ _ w (X.isLevel.2 k) g (w.I_le_D d), by rw [r.2.1.2 w ⟨le m, k⟩ g d, r'.2.1.2 w ⟨le m, k⟩ g d]]

theorem rep_tw (r : Retr 𝒯 X T) : (r.rep x).map (An.Two.Aux.tw R 𝒯.d) = XiInduction.rep x r.φ := MonoidHom.ext fun g => Matrix.ext fun i k => by
  rw [XiInduction.rep_apply]
  change An.Two.Aux.tw R 𝒯.d (of _ (r.φ (T.toCl g)) * algebraMap R⟦X⟧ _ ((onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g)))).1 * algebraMap R R⟦X⟧ (x g i k))) = _
  rw [map_mul, tw_alg, tw_of, mul_right_comm, ← map_mul, ← mul_assoc, ← Units.val_mul, ← map_mul (onePow R), mul_div_cancel, mul_comm]

variable (m : An.Two.Maps 𝒯.E R 𝒯.d)

set_option maxHeartbeats 600000 in
theorem exists_conds (h : Small T x) {c : Half u × ν → _} (far : IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) c) : ∃ C : Conds B F ν (An.Two 𝒯.E R), ∀ r : Retr 𝒯 X T,
    m.edge (xi (An.Two.of _ _) (r.rep x) T C) = r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) (fun i => (c i).map (𝒯.E.spec (algebraMap R (𝕆 R)))) ∧
    ∀ v, IsPos t ((algebraMap R _).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (inc R 𝒯.G) (cpt (XiInduction.rep x r.φ) v) (C.map m.mc v) := by
  have hp : p ≠ 2 := by have := h7.1; omega
  obtain ⟨C, a, b⟩ : ∃ C : Conds B F ν (An.Two 𝒯.E R), C u = (fun i => (c i).map m.here) ∧ ∀ v ≠ u, C v = fun i => (away t j x v i).map m.away :=
    ⟨Function.update ((away t j x).map m.away) u _, Function.update_self .., fun _ n => Function.update_of_ne n ..⟩
  refine ⟨C, fun r => ⟨?_, fun v => ?_⟩⟩
  · rw [MC.map_xi, Retr.xi]
    refine congrArg₂ (xi · (r.rep x) T ·) (RingHom.ext m.edge_of) (Function.eq_update_iff.2 ⟨funext fun i => ?_, fun v n => funext fun i => ?_⟩)
    · rw [Conds.map, a]; exact form_map _ (m.edge_here 𝒯.ℓ_eq) _
    · rw [Conds.map, b v n]; exact form_map _ (m.edge_away 𝒯.ℓ_eq) _
  have key {Λ A : Type} [CommRing Λ] [IsCNL Λ] [CommRing A] [IsCNL A] {f : Λ →+* A} {ρ} {c : Half v × ν → _} (i : R →+* Λ) (k : IsPos t (i.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) f ρ c) (e : AtEdge f ρ)
      (φ : Λ →+* 𝕀 R 𝒯.G) (a : A →+* An.Two 𝒯.E R) (eq : cpt (r.rep x) v = ρ.map φ) (hC : C v = fun i => (c i).map a) (sq : ∀ z, a (f z) = An.Two.of _ _ (φ z))
      (al : ∀ z, φ (i z) = algebraMap R⟦X⟧ _ (.C z)) (_ : IsLocalHom (m.mc.comp a)) (_ : IsLocalHom φ) :
      IsPos t ((algebraMap R _).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (inc R 𝒯.G) (cpt (XiInduction.rep x r.φ) v) (C.map m.mc v) := by
    have := local_tw (R := R) (d := 𝒯.d)
    have z : cpt (XiInduction.rep x r.φ) v = ρ.map ((An.Two.Aux.tw R 𝒯.d).comp φ) := by rw [← rep_tw]; exact congrArg (fun ρ : MatRep _ ν _ => ρ.map (An.Two.Aux.tw R 𝒯.d)) eq
    rw [z, show C.map m.mc v = fun i => (c i).map (m.mc.comp a) from funext fun i => by rw [Conds.map, hC]; exact form_map _ (fun _ => rfl) _,
      ← show ((An.Two.Aux.tw R 𝒯.d).comp φ).comp i = algebraMap R _ from RingHom.ext fun z => (congrArg (An.Two.Aux.tw R 𝒯.d) (al z)).trans (tw_alg R 𝒯.d _), RingHom.comp_assoc]
    exact k.map hp e _ _ (RingHom.ext fun z => (congrArg m.mc (sq z)).trans (m.mc_of _)) (by rw [← z]; exact (XiInduction.atEdge_and_isPos_cnd B t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) r.φ h v).1)
  obtain rfl | n := eq_or_ne u v
  · have := CohomologyPosition.EdgeBoundaryRing.isCompleteNoetherianLocal_boundaryRing R 𝒯.top
    exact key _ far.isPos far.edge _ m.here r.cpt_here a m.here_of (fun _ => mapCoeff_algebraMap ..) (local_here 𝒯.ℓ_eq m 𝒯.top)
      ⟨fun z => by rw [Iwasawa.isUnit_iff, Iwasawa.isUnit_iff, aug_mapCoeff]; exact .map PowerSeries.constantCoeff⟩
  have : IsCNL R⟦X⟧ := {}
  have k := isPos_away (t := t) (j := j) h v
  exact key _ k.2 k.1 (algebraMap _ _) m.away (r.cpt_away n.symm) (b v n.symm) m.away_of (fun _ => rfl)
    ⟨fun z => by rw [RingHom.comp_apply, m.mc_away 𝒯.ℓ_eq, Iwasawa.isUnit_iff, AlgHom.commutes]; exact id⟩ ⟨fun z => by rw [Iwasawa.isUnit_iff, AlgHom.commutes]; exact id⟩

variable [IsDomain R] [IsIntegrallyClosed R] (h : Small T x) (h' : Small T x') {P : Matrix ν ν R} (det : P.det ≠ 0) (e : ∀ g, x g * P = P * x' g)
include h h' det e

set_option maxHeartbeats 600000 in
theorem exists_factor {j} {C : Conds B F ν (An.Two 𝒯.E R)} (pos : ∀ (r : Retr 𝒯 X T) v, IsPos t ((algebraMap R _).comp j) (inc R 𝒯.G) (cpt (XiInduction.rep x r.φ) v) (C.map m.mc v))
    (r₀ : Retr 𝒯 X T) : ∃ a b : MC.𝔸 R 𝒯.G, a ≠ 0 ∧ ∀ r : Retr 𝒯 X T, ∃ w, IsUnit w ∧ a * push _ r.φ (Xi B t j x' T) = inc R _ w * b * m.mc (xi (An.Two.of _ _) (r.rep x) T C) := by
  have hp : p ≠ 2 := by have := h7.1; omega
  have eQ (g) : x' g * P.adjugate = P.adjugate * x g := smul_right_injective _ det (by
    have := congr(P.adjugate * $(e g) * P.adjugate).symm
    rw [← mul_assoc _ P, P.adjugate_mul] at this
    simpa only [mul_assoc, P.mul_adjugate, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] using this)
  obtain ⟨a, b, ne, H⟩ := XiIsogeny.push_isog B 𝒯.G t j h h' det P.mul_adjugate P.adjugate_mul e eQ
  have ed (r : Retr 𝒯 X T) (v) := (XiInduction.atEdge_and_isPos_cnd B t j r.φ h v).1
  have k := XiInduction.atEdge_and_isPos_cnd B t j r₀.φ h'
  have rp (x : MatRep F.G ν R) : XiInduction.rep x r₀.φ = _ := Det.map_pu_utw_eq_utw_comp r₀.φ F.ε _ x
  choose M hM using fun v i => ((pos r₀ v).isForm_iff hp (ed r₀ v)).1 (((k v).2.form i).comp hp (k v).1 (ed r₀ v) (X := P.adjugate.map (algebraMap R _))
    fun g => by rw [rp, rp]; exact XiIsogeny.universalTwist_mul_comm_of_intertwines eQ _ _)
  refine ⟨a, b * ∏ v, Matrix.det (M v), ne, fun r => ?_⟩
  have eq (v : B.PrimesAboveP F.K) : cpt (XiInduction.rep x r.φ) v = cpt (XiInduction.rep x r₀.φ) v := by
    rw [← rep_tw, ← rep_tw]
    refine congrArg (fun ρ : MatRep _ ν _ => ρ.map (An.Two.Aux.tw R 𝒯.d)) (?_ : cpt (r.rep x) v = cpt (r₀.rep x) v)
    obtain rfl | n := eq_or_ne v u; exacts [by rw [r.cpt_here, r₀.cpt_here], by rw [r.cpt_away n, r₀.cpt_away n]]
  have := local_tw (R := R) (d := 𝒯.d)
  obtain ⟨w, hw, H⟩ := H r.φ
  obtain ⟨s, hs⟩ := xi_map (B := B) (r.isRep h) h.tame (An.Two.Aux.tw R 𝒯.d)
  refine ⟨w * s, hw.mul s.isUnit, ?_⟩
  rw [H, XiInduction.cnd_eq_of_eq_on_decomposition B t j x' fun w k => agree r r₀ w (X.isLevel.2 k),
    MC.xi_change (XiInduction.isRep_rep r.φ h) h.tame (fun v => (ed r v).regular) (c := C.map m.mc) M (fun v => by rw [eq]; exact hM v), ← rep_tw,
    hs _ _ _ (fun v => by have := (pos r v).cycle; rwa [← rep_tw] at this), MC.map_xi, show m.mc.comp (An.Two.of _ _) = (inc R _).comp (An.Two.Aux.tw R 𝒯.d) from RingHom.ext m.mc_of, map_mul]
  ring

set_option maxHeartbeats 600000 in
theorem isSel {Θ} (le : Q ≤ S) (sim : Sim (tameKer X.set Q.set T) Θ (Xi B t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) x' T)) (m₀ : Retr 𝒯 X T → An.Two.Maps 𝒯.E₀ R 𝒯.d)
    (θ : Retr 𝒯 X T → An.Two 𝒯.E₀ R) (v : Retr 𝒯 X T → MC.𝔸 R 𝒯.G) (un : ∀ r, IsUnit (v r)) (same : ∀ r r', v r = v r') (eq : ∀ r : Retr 𝒯 X T, push _ r.φ Θ = v r * (m₀ r).mc (θ r)) :
    IsSel t S j x fun r : Retr 𝒯 X T => Edge.map 𝒯.hom (.id _) ((m₀ r).edge (θ r)) := by
  obtain ⟨c, far⟩ := exists_farPos (Half u × ν) t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) (by have := h7.1; omega) 𝒯.top 𝒯.isLocal (h.isRep.cont.pull (B.loc F.K u.emb).continuous) (fun _ => h.one _) (card_half u)
  obtain em | ⟨⟨r₀⟩⟩ := isEmpty_or_nonempty (Retr 𝒯 X T); · exact ⟨c, 1, far, fun r => em.elim r.1⟩
  obtain ⟨⟨⟨m⟩, -⟩⟩ := An.Two.nonempty R 𝒯.ℓ_eq
  choose θ' mc ed using fun r => exists_two 𝒯.ℓ_eq m 𝒯.hom (m₀ r) (θ r)
  obtain ⟨C, hC⟩ := exists_conds (X := X) m h far
  obtain ⟨a, b, ne, H⟩ := exists_factor m h h' det e (fun r => (hC r).2) r₀
  obtain ⟨s, β, us, -, supp, rfl⟩ := sim
  have this (r : Retr 𝒯 X T) : ∃ w : (𝕀 R 𝒯.G)ˣ, a * v r₀ * m.mc (θ' r) = push _ r.φ β * b * m.mc (An.Two.of _ _ w.1 * xi (An.Two.of _ _) (r.rep x) T C) := by
    obtain ⟨w, uw, H⟩ := H r
    obtain ⟨z, hz⟩ := (An.Two.Aux.tw_bij R 𝒯.d).2 (push _ r.φ s * w)
    obtain ⟨z, rfl⟩ := (local_tw (d := 𝒯.d)).1 z (by rw [hz]; exact (us.map _).mul uw)
    refine ⟨z, ?_⟩
    rw [mc, same r₀ r, mul_assoc, ← eq, map_mul m.mc, (m.mc_of _).trans (congrArg (inc R _) hz), map_mul, map_mul, map_mul, XiInduction.push_inc, mul_left_comm, H]; ring
  choose w hw using this
  refine ⟨c, fun r => Units.map (inc R _).toMonoidHom (w r), far, fun r r' => ?_⟩
  have k : θ' r * (An.Two.of _ _ (w r').1 * xi (An.Two.of _ _) (r'.1.rep x) T C) = θ' r' * (An.Two.of _ _ (w r).1 * xi (An.Two.of _ _) (r.1.rep x) T C) :=
    m.mc_injective 𝒯.ℓ_eq (mul_left_cancel₀ (mul_ne_zero ne (un r₀).ne_zero) (by
      rw [map_mul _ (θ' r), map_mul _ (θ' r'), ← mul_assoc, ← mul_assoc, hw, hw, Tr.push_congr supp (agree_ker le r r'), mul_right_comm]))
  replace k := congrArg m.edge k
  simp only [map_mul m.edge, ed, (hC _).1, m.edge_of] at k
  simp only [Units.smul_def, Algebra.smul_def]; exact k

end ArtinAllFields.EF.Companions₂.LatticeIndependence
