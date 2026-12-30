import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.LevelLowering
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {Λ R A : Type} [CommRing Λ]
  [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]
  [IsScalarTower ℂ_[p] R A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A]
  {𝔈 : Curve p} (V : Values B W) (F : ∀ v : B.PrimesAboveP L, Model 𝔈 v.K) (𝒱 : Weight W.N)

variable {V F 𝒱}

namespace Low
variable (C : Type) [NontriviallyNormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra C A] [IsScalarTower ℂ_[p] C A] [FiniteDimensional C A] {J : Jet X R A} {c : Bool → Aˣ} {y : Bool → L.toSubgroup}
  {S T Q : Set (Place p)} {w : Place p}

variable (hV : V.Laws) (hT : J.Takes V 1)
include hV hT

theorem HasScalarAtLevel.push [lev : Fact (IsLevel L.toSubgroup S)] (h : HasScalarAtLevel V F 𝒱 J c y T) (eT : T = S ∪ w.prime L) (sub : X.S₀ ⊆ S) (hw : w ∉ S)
    {φ : L.toSubgroup} (hφ : w.IsFrob L φ) {P} (hP : X.Euler 1 w P) : ∃ σ : Scalar F 𝒱 (Cl L.toSubgroup S) A, J.IsJetEquivariant 1 σ ∧ ∀ t,
      (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = (edge B L S).θ ζ n * δ → IsCrit B W t (tw 1 χ) →
        σ (fun v => (J.line v).t (F v) 𝒱 t (B.comp v.emb (tw 1 χ))) (fn χ) = c t * (χ (toCl _ S (y t)) * V.scal t J.ϰ n (tw 1 χ) : ℂ_[p]) •
          ((P.map J.ι).eval (algebraMap ℂ_[p] A (χ (toCl _ S φ))) * (edge B L S).val J.ι (V.Θ X 1 S t) χ) := by
  have i : Fact (IsLevel L.toSubgroup T) := ⟨eT ▸ lev.1.union (w.isPrimeSet_prime _)⟩
  have le : S ⊆ T := eT ▸ Set.subset_union_left
  obtain ⟨σ, equi, val⟩ := h i
  have a := hT S sub fun _ _ _ _ => rfl
  have b := hT T (sub.trans le) fun _ _ _ _ => rfl
  obtain ⟨π, hom, e, norm⟩ : ∃ (π : _) (hom : (edge B L T).IsHom (edge B L S) π), (∀ g, π (toCl _ T g) = toCl _ S g) ∧
    ∀ t, Edge.map hom (.id Λ) (V.Θ X 1 T t) = eul _ P (toCl _ S φ) * V.Θ X 1 S t :=
    ⟨_, isHom_map B le_rfl le, map_toCl le, b.1.norm hV hw eT hφ a.1 hP le⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Scalar F 𝒱 (Cl L.toSubgroup S) A, ∀ t χ, τ t (fn χ) = σ t (fn (χ.comp π)) :=
    ⟨(ContinuousLinearMap.precomp A (ContinuousMap.compCLM ℂ_[p] ℂ_[p] π.toContinuousMap)).compContinuousMultilinearMap σ, fun _ _ => rfl⟩
  refine ⟨τ, fun χ => ?_, fun t => ?_⟩
  · have k (v : B.PrimesAboveP L) : (χ.comp π).comp (B.comp v.emb (toCl _ T)) = χ.comp (B.comp v.emb (toCl _ S)) :=
      ContinuousMonoidHom.ext fun u => congrArg χ (e _)
    simpa only [k, hτ] using equi (χ.comp π)
  refine ((Edge.Far.comp (val t) hom.mem).and (far_of_near ((Edge.val_map _ J.point hom (.id Λ) (b.2 t).1).and
    (val_poly_mul _ J.point (a.2 t).1 P (toCl _ S φ))))).mono fun n δ _ ⟨v, k⟩ ζ χ eχ crit => ?_
  have tw' : tw 1 (χ.comp π) = tw 1 χ := ContinuousMonoidHom.ext fun g => congrArg (1 * χ ·) (e g)
  specialize v ζ (χ.comp π) (by
    rw [eχ, ← Edge.θ_comp (E := edge B L T) (E' := edge B L S) (φ := π) ((toCl_surjective _ _).forall.2 fun g => by
      rw [e, Base.edge_ℓ, Base.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply])]
    rfl)
  specialize k ζ
  rw [tw'] at v
  rw [← eχ, norm, eul, RingHom.comp_id] at k
  rw [hτ, v crit, ← k.1, k.2, ContinuousMonoidHom.comp_toFun, e]

include C

theorem HasScalarAtLevel.step (h : HasScalarAtLevel V F 𝒱 J c y (S ∪ w.prime L)) (sub : X.S₀ ⊆ S) (hw : w ∉ S) (m : Moves B L S w) {P} (hP : X.Euler 1 w P) :
    HasScalarAtLevel V F 𝒱 J c y S := fun _ => by
  obtain ⟨l, hl, φ, hφ, ne⟩ := m
  have lD : ∀ d ∈ (edge B L S).D, l d = 1 := edge_D_le hl
  obtain ⟨σ, equi, val⟩ := h.push hV hT rfl sub hw hφ hP
  obtain ⟨D, lin, hD⟩ := exists_div C l (φ := toCl _ S φ) (fun s hs => by
    obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup (p := p) hs
    obtain ⟨n, hn⟩ := Cl.exists_pow_mem U
    exact mem_atTop_sets.2 ⟨n, fun m le => hU (show _ ^ _ ∈ U by rw [← Nat.sub_add_cancel le, pow_add, pow_mul]; exact hn _)⟩) ne
    (P := P.map J.ι) ⟨0, by simp [hP.coeff_zero]⟩
  have loc (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) (ξ : Chars (Multiplicative ℤ_[p]) ℂ_[p]) {g} (h : l g = 1) : (χ * ξ.comp l) g = χ g := by simp [h]
  refine ⟨_, equi.map D lin fun χ μ k => hD χ μ 0 fun ξ _ a _ =>
    (k _ fun v => ContinuousMonoidHom.ext fun u => loc χ ξ (hl v u)).trans (mul_zero _).symm, fun t r hr => ?_⟩
  filter_upwards [val t r hr, far_of_near (exists_measure _ J.point ((hT S sub fun _ _ _ _ => rfl).2 t).1 lD (toCl _ S (y t))) r hr]
    with n v meas ev δ hδ ζ χ e crit
  obtain ⟨μ, hμ⟩ := meas ev δ hδ ζ
  rw [← e, show ⇑(Chars.toFn (G := Cl L.toSubgroup S) (C := ℂ_[p])) = fn from rfl] at hμ
  refine (hD χ _ ((V.scal t J.ϰ n (tw 1 χ) • (c t).1) • μ) fun ξ fin a ha => ?_).trans ?_
  · have ball : δ * ξ.comp l ∈ Chars.ball ℂ_[p] (edge B L S).D r := fun d hd => by rw [loc δ ξ (lD d hd)]; exact hδ d hd
    have same (v : B.PrimesAboveP L) : B.comp v.emb (tw 1 χ) = B.comp v.emb (tw 1 (χ * ξ.comp l)) :=
      ContinuousMonoidHom.ext fun u => congr_arg (1 * ·) (loc χ ξ (hl v u)).symm
    simp only [Values.scal, same, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine (v ev _ ball ζ _ (by rw [e, mul_assoc]) (isCrit_tw_mul (ξ := ξ.comp l) crit ((Chars.pull l).isOfFinOrder fin))).trans ?_
    rw [ha, hμ]
    simp only [Values.scal, Algebra.smul_def, RingHom.map_mul]; ring
  · specialize hμ 1
    rw [show χ * ContinuousMonoidHom.comp 1 l = χ from mul_one χ] at hμ
    rw [ContinuousLinearMap.smul_apply, hμ, smul_eq_mul]
    simp only [Algebra.smul_def, RingHom.map_mul]; ring

theorem HasScalarAtLevel.steps (h : HasScalarAtLevel V F 𝒱 J c y (S ∪ Q)) (euler : ∀ w ∉ X.S₀, ∃ P, X.Euler 1 w P) (lev : IsLevel L.toSubgroup S) (sub : X.S₀ ⊆ S)
    (hQ : IsPrimeSet L.toSubgroup Q) (m : ∀ w ∈ Q, Moves B L S w) : HasScalarAtLevel V F 𝒱 J c y S := by
  obtain ⟨n, v, hv⟩ := hQ.exists_reps
  replace m := fun i => m _ (hv.mem i)
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin n), Q = ⋃ i ∈ s, (v i).prime L := ⟨.univ, Set.ext fun w => by
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨hv.surj w, fun ⟨i, g, h, e⟩ => e ▸ hQ.stable g h _ (hv.mem i)⟩⟩
  clear hv hQ
  induction s using Finset.induction generalizing S with
  | empty => simpa using h
  | insert i s _ ih =>
  rw [Finset.set_biUnion_insert, ← Set.union_assoc] at h
  replace h := ih (lev.union ((v i).isPrimeSet_prime _)) (sub.trans Set.subset_union_left)
    (fun j => (m j).elim fun l k => ⟨l.comp (Cl.map le_rfl Set.subset_union_left), by
      simpa only [Base.comp_apply, ContinuousMonoidHom.comp_toFun, map_toCl] using k⟩) h
  by_cases k : v i ∈ S
  · rwa [Set.union_eq_left.2 fun _ m => (Rep.HartogsAlgebra.prime_iff lev.stable m).2 k] at h
  · exact (euler _ fun z => k (sub z)).elim fun _ => h.step C hV hT sub k (m i)

end Low

theorem Jet.ScalarsFrom.lower (C : Type) [NontriviallyNormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra C A] [IsScalarTower ℂ_[p] C A] [FiniteDimensional C A] {J : Jet X R A} {c y S₁} (h : J.ScalarsFrom V F 𝒱 c y S₁)
    (lev : IsLevel L.toSubgroup S₁) (hV : V.Laws) (hT : J.Takes V 1) (hμ : Deep.HasMu L.toSubgroup)
    (euler : ∀ w ∉ X.S₀, ∃ P, X.Euler 1 w P) : J.ScalarsFrom V F 𝒱 c y X.S₀ := by
  rintro S hS sub ⟨l, l1, hl⟩
  obtain ⟨φ, hφ, ne⟩ : ∃ φ : L.toSubgroup, eps p φ = 1 ∧ l (toCl _ S φ) ≠ 1 := by
    have lD : ∀ d ∈ (edge B L S).D, l d = 1 := edge_D_le hl
    obtain ⟨g, hg⟩ := (toCl_surjective _ _).exists.1 (DFunLike.ne_iff.1 l1)
    obtain ⟨n, n0, τ, hτ, e⟩ := exists_inertia_eps B g 1
    exact ⟨g ^ n / τ, by simp [e], by simpa [lD _ (mem_edge_D hτ), n0] using hg⟩
  have odd : p ≠ 2 := by have := B.seven_le; omega
  obtain ⟨Q, hQ, nice, sp⟩ := Rep.HartogsAlgebra.exists_spare odd (hμ.complex odd) (hS.1.union lev.1) (𝒞 := {g | l g ≠ 1}) Set.subset_union_left fun g => by
    by_cases k : l (toCl _ S (g * φ)) = 1
    · exact ⟨φ ^ 2, by simp [hφ], by simpa using ne, by rwa [Set.mem_setOf, sq, ← mul_assoc, map_mul, map_mul l, k, one_mul]⟩
    · exact ⟨φ, hφ, ne, k⟩
  have hU := hS.1.union hQ
  refine Low.HasScalarAtLevel.steps C hV hT (.steps C hV hT (fun _ => ?_) euler hU (sub.trans Set.subset_union_left) (lev.1.diff hS.1.stable) fun w m => ?_)
    euler hS.1 sub hQ (fun w m => ⟨l, hl, (nice w m).2.2⟩) hS
  · refine h _ (fun w m => (em _).imp .inl (⟨m, ·⟩)) ⟨l.comp (Cl.map le_rfl fun _ m => .inl (.inl m)), DFunLike.ne_iff.2 ⟨toCl _ _ φ, ?_⟩, fun v u => ?_⟩
    exacts [(congrArg l (Low.map_toCl _ _)).trans_ne ne, (congrArg l (Low.map_toCl _ _)).trans (hl v u)]
  obtain ⟨ψ, f⟩ := w.exists_isFrob L
  obtain ⟨a, o, e, -⟩ := (sp _ hU.stable Set.subset_union_right).frob w (.inr m.1) ψ f
  refine ⟨a, fun v u => ?_, ⟨ψ, f.1⟩, f, by simp [← cl_coe, e]⟩
  have k := hS.1.2 (B.place_mem v.emb)
  rw [Base.comp_apply, ← cl_coe]
  exact o _ (.inl k) (fun z => m.2 ((Rep.HartogsAlgebra.prime_iff hS.1.stable z).1 k)) _ (B.mem_D.2 ⟨_, rfl⟩)

end ArtinSoluble.L.Multivectors
