import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part06

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
theorem en_eq {C E Z V : Type} [Field C] [AddCommGroup E] [Module C E] [AddCommGroup Z] [Module C Z] [AddCommGroup V] [Module C V] {m : ℕ} {j : Fin m → Z →ₗ[C] E} {ι : Fin m → V →ₗ[C] Z} {g s t} (a : ∀ i, ι i ∘ₗ g = s ∘ₗ ι i) (b : ∀ i, j i ∘ₗ s = t ∘ₗ j i) (v) :
    (∑ i, j i ∘ₗ ι i) (g v) = t ((∑ i, j i ∘ₗ ι i) v) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (j i) (LinearMap.congr_fun (a i) v)).trans (LinearMap.congr_fun (b i) _)
theorem en_li {K A I : Type} [NormedField K] [NormedCommRing A] [Module K A] {r m : ℕ} (L : Lr r K A) (h : ∀ (s : K) (y : A), s • y = L.c s * y) {y : I → Fin m → A} (o : LinearIndependent K y) : LinearIndependent K fun q i => L.co (y q i) := by
  let f : A →ₗ[K] LaurentCoefficientFamily r K := { toFun := L.co, map_add' := map_add L.co, map_smul' := fun s y => by ext j n; rw [h]; exact coeff_const_mul₂ L s y j n }
  exact o.map' (f.compLeft (Fin m)) (LinearMap.ker_eq_bot.2 fun u v o => funext fun i => eq_of_forall_coeff_eq L fun j n => congrArg (· i j n) o)
variable {l : ℕ} [hl : Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {M M' : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {r r' n₀ n' m : ℕ} {S : Sv Λ.P r} {S' : Sv Λ.P r'} {X : ModelInDiscsAtInfinity M τ S.C} {X' : ModelInDiscsAtInfinity M' τ S'.C}
  {Φ : Fa Λ.E S (Fin n₀)} (Φ' : Fa Λ.E S' (Fin n')) {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (ι : Fin m → V →ₗ[ℚ_[l]] S.Z)
theorem sectionTwo_lemma10 (sp : LatticesFilledFormDefinite Φ Λ.Y X) : ∀ j ∈ InducedHomLattice X Λ.E, (∀ q, Λ.Y.I q ∘ₗ j ∈ InducedHomLattice X Λ.E) ∧ ∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = Λ.E.V.g σ ∘ₗ j := by
  refine Exists.elim sp.2.1 fun n bl => Exists.elim bl fun v bl => Exists.elim bl fun v' bl => Exists.elim bl fun N bl => ?_
  refine Exists.elim (hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n v v' N bl) fun _ w => Exists.elim w fun _ w => Exists.elim w fun _ w => Exists.elim w fun _ w => Exists.elim w fun _ w0 => ?_
  have w := w0.2.2.2
  exact fun j o => ⟨(w j o).2.1, (w j o).2.2.1⟩
set_option maxHeartbeats 400000 in
theorem sectionTwo_lemma1 (sp : LatticesFilledFormDefinite Φ Λ.Y X) (ad : FirstAuxCondition₂ Φ) : ∀ j : Fin m → InducedHomLattice X Λ.E, ∃ N ≠ (0 : ℤ), ∃ ν : Fin m × Fin n₀ → ℤ, ∑ i, (∑ t, ν (i, t) • Φ.J t) ∘ₗ ι i = N • ∑ i, (j i).1 ∘ₗ ι i ∧ ∀ j : Fin m → InducedHomLattice X Λ.E, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 ∘ₗ ∑ t, ν (i, t) • Φ.J' t = 0 :=
  exists_combination_comp_eq_smul_and_annihilates ι (q := Λ.Y.I) (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).2.1 (r_q Λ) (fun j o => (sectionTwo_lemma10 sp j o).1) (fun t => ⟨(sp.2.2.1 t).1, (sp.2.2.1 t).2.1.2⟩) (fun j o => (sp.2.2.2.1 j o).imp fun _ u => ⟨u.1, (r_cl u.2).imp fun _ => Eq.symm⟩) (sp.2.2.2.2.2 ad m)
set_option maxHeartbeats 400000 in
theorem sectionTwo_lemma2 (sp : LatticesFilledFormDefinite Φ Λ.Y X) (t e) : S.V.π (Φ.J' t e) = ((ε : ℤ) * l) ^ Λ.f • Φ.J' t e := ((sp.2.2.1 t).2.1.1 e).trans ((congrArg (Φ.J' t) (r_pi Λ e)).trans (map_zsmul (Φ.J' t) _ e))
variable (S) in
def enL : S.Z →+ S.K := .mk' (lg0 S) sectionTwo_lemma9
variable (S) in
def enT (γ : PolarIndex r) : S.Z →+ ℂ_[l] := Λ.P.θ.toAddMonoidHom.comp (S.V.lg γ)
section
variable [Module ℂ_[l] S.K] (h : ∀ (s : ℂ_[l]) (y : S.K), s • y = S.C.c s * y)
include h
theorem sectionTwo_lemma3 {I : Type} {y : I → Fin m → S.K} (o : LinearIndependent ℂ_[l] y) : LinearIndependent ℂ_[l] fun q i => S.C.co (y q i) :=
  en_li S.C.toLr h o
theorem sectionTwo_lemma4 (rl : ClassesAreLogarithms Φ) : ∃ e : Fin 2 → Λ.E.toSv.Z, ∀ s γ, ∃ d : Fin 2 → ℂ_[l], ∀ t, enH Φ Φ' s γ t = ∑ p, d p • enL S (Φ.J' t (e p)) := by
  refine Exists.elim rl fun e rl => Exists.elim rl fun c rl => Exists.elim rl fun d rl => ?_
  refine ⟨e, fun s γ => ⟨fun p => po (S'.C.co (S'.C.h (Φ'.u s))) γ * d p - po (S'.C.co (S'.C.h (Φ'.v s))) γ * c p, fun t => ?_⟩⟩
  rw [enH, (rl t).1, (rl t).2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => (fun _ _ _ _ _ => by rw [map_sub, map_mul, map_mul]; ring : ∀ (a b c d : ℂ_[l]) (y : S.K), S.C.c a * (S.C.c b * y) - S.C.c c * (S.C.c d * y) = S.C.c (a * b - c * d) * y) _ _ _ _ _ |>.trans (h ..).symm
set_option maxHeartbeats 400000 in
theorem sectionTwo_lemma5 (bf : ObstructionBilinear) (lk : LinkingTerms Φ Φ') (z : S.Z) (o : ∃ c : ℕ, l ^ c • S.at z 0 = 0) : ∃ P : S.K →ₗ[ℂ_[l]] ℂ_[l], ∀ s γ t, P (enH Φ Φ' s γ t) = enT S' γ (Φ'.J' s (Φ.J t z)) :=
  Exists.elim (sectionTwo_lemma8 bf lk z o) fun x u => Exists.elim u fun ω u =>
  ⟨⟨⟨fun y => x * S.C.re (y * ω), fun _ _ => by rw [add_mul, bundledCover_residue_add, mul_add]⟩, fun s y => show x * S.C.re (s • y * ω) = s * (x * _) by rw [h, mul_assoc, re_const_mul, mul_left_comm]⟩, u⟩
end
set_option maxHeartbeats 400000 in
theorem sectionTwo_lemma6 (bf : ObstructionBilinear) (lk : LinkingTerms Φ Φ') (ν : Fin m → Fin n' × Fin n₀ → ℤ) (h1 : ∀ i γ, ∑ p, ν i p • enH Φ Φ' p.1 γ p.2 = 0) : ∃ N ≠ (0 : ℤ), ∃ φ : Fin m → Pic Ω F →+ Pic Ω F, (∀ i, IsCorrespondence₂ (φ i)) ∧
    ∀ (N' : ℤ) w (z : Fin m → S.Z) (y : Fin m → ℕ → _), ∑ i, ∑ p, Φ'.J' p.1 ((ν i p • Φ.J p.2) (z i)) = N' • w → (∀ i, X.PicardSequenceMapsTo (y i) (z i) ∧ y i 0 = 0) → X'.PicardSequenceMapsTo (∑ i, φ i ∘ y i) ((N * N') • w) := by
  refine Exists.elim (exists_addSubgroup_picard_incidence X') fun B hB => ?_
  have t0 := fun i => sectionTwo_lemma7 X X' bf lk (ν i) (h1 i)
  have ef : ∃ f : Fin m → S.Z → S'.Z, ∀ i z, ∑ p, Φ'.J' p.1 ((ν i p • Φ.J p.2) z) = f i z := ⟨_, fun _ _ => rfl⟩
  refine Exists.elim ef fun f e => ?_
  have t1 : ∀ i, ∃ N ≠ (0 : ℤ), ∃ φ : Pic Ω F →+ Pic Ω F, IsCorrespondence₂ φ ∧ ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → (φ ∘ y, N • f i z) ∈ B := fun i =>
    (t0 i).imp fun N o => ⟨o.1, o.2.imp fun φ u => ⟨u.1, fun y z p q => (hB ..).2 ((congrArg (fun w => X'.PicardSequenceMapsTo (φ ∘ y) (N • w)) (e i z)).mp (u.2 y z p q))⟩⟩
  have t2 := exists_common_ne_zero_multiple (P := fun i N (φ : Pic Ω F →+ Pic Ω F) => IsCorrespondence₂ φ ∧ ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → (φ ∘ y, N • f i z) ∈ B) (· • ·) (fun i N φ c o => ⟨cr_zsmul o.1 c, fun y z u v => (congrArg (fun w => (⇑(c • φ) ∘ y, w) ∈ B) (mul_smul c N (f i z))).mpr (zsmul_mem (o.2 y z u v) c)⟩) t1
  exact t2.imp fun N n => ⟨n.1, n.2.imp fun φ hφ => ⟨fun i => (hφ i).1, fun _ _ z y q o => (hB ..).1 (sum_mul_smul_mem_addSubgroup B (fun i => (hφ i).2 _ _ (o i).1 (o i).2) ((Finset.sum_congr rfl fun i _ => e i (z i)).symm.trans q))⟩⟩
end ProPGrothendieck.ProPGrothendieckLemmas
