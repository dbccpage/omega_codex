import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.CoboundarySquared
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CapCoboundaryValue
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
open Matrix

section lists
variable {I A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem cob_hom (g : A →+ B) (s : List I) : ∀ (F : List I → A), cob (fun u => g (F u)) s = g (cob F s) := by
  induction s with
  | nil => intro F; simp [ArtinGaloisProofs.EilenbergZilberSlant.cob_nil]
  | cons x s ih => intro F; rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ih (fun u => F (x :: u)), map_sub]

variable {δ : Type} [Fintype δ]

def vecMulAddHomMatrix (v : δ → ℂ) : Matrix δ δ ℂ →+ (δ → ℂ) := AddMonoidHom.mk' (fun M => v ᵥ* M) (fun M M' => by simp [Matrix.vecMul_add, Matrix.add_vecMul])
def vecMulAddHomVector (M : Matrix δ δ ℂ) : (δ → ℂ) →+ (δ → ℂ) := AddMonoidHom.mk' (fun v => v ᵥ* M) (fun v v' => by simp [Matrix.vecMul_add, Matrix.add_vecMul])

theorem cup_cob (k : ℕ) : ∀ (θ : List I → δ → ℂ) (M : List I → Matrix δ δ ℂ) (t : List I), k + 2 ≤ t.length →
    cob (fun t => θ (t.take (k + 1)) ᵥ* M (t.drop k)) t =
      cob θ (t.take (k + 2)) ᵥ* M (t.drop (k + 1)) + ((-1 : ℤ) ^ k) • (θ (t.take (k + 1)) ᵥ* cob M (t.drop k)) := by
  induction k with
  | zero =>
    intro θ M t ht
    match t, ht with
    | x :: y :: t'', _ =>
      have h1 : (fun u => θ ((x :: u).take (0 + 1)) ᵥ* M ((x :: u).drop 0)) = fun u => vecMulAddHomMatrix (θ [x]) (M (x :: u)) := by
        funext u; simp [vecMulAddHomMatrix]
      rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, h1, cob_hom]
      simp only [vecMulAddHomMatrix, AddMonoidHom.mk'_apply, List.take_succ_cons, List.take_zero, List.drop_zero, List.drop_succ_cons,
        ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ArtinGaloisProofs.EilenbergZilberSlant.cob_nil, pow_zero, one_smul, zero_add]
      simp only [List.take_nil, sub_zero, Matrix.sub_vecMul, Matrix.vecMul_sub]
      abel
  | succ k ih =>
    intro θ M t ht
    match t, ht with
    | x :: t', ht =>
      have ht' : k + 2 ≤ t'.length := by simp at ht; omega
      have h1 : (fun u => θ ((x :: u).take (k + 1 + 1)) ᵥ* M ((x :: u).drop (k + 1))) =
          fun u => θ (x :: u.take (k + 1)) ᵥ* M (u.drop k) := by
        funext u; simp [List.take_succ_cons, List.drop_succ_cons]
      have ih' := ih (fun v => θ (x :: v)) M t' ht'
      rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, h1, ih']
      have e1 : (x :: t').take (k + 1 + 2) = x :: t'.take (k + 2) := rfl
      have e2 : (x :: t').drop (k + 1 + 1) = t'.drop (k + 1) := rfl
      have e3 : (x :: t').take (k + 1 + 1) = x :: t'.take (k + 1) := rfl
      have e4 : (x :: t').drop (k + 1) = t'.drop k := rfl
      rw [e1, e2, e3, e4, ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, Matrix.sub_vecMul, pow_succ, mul_neg_one, neg_smul]
      abel

theorem coboundary_shuffle_swap_of_cocycle {I' : Type} (c : List (I × I') → A) (hcob : cob c = 0) (hnil : c [] = 0) (s : List I)
    (r : List I') : cob (fun r => ez c s r) r = ((-1 : ℤ) ^ s.length) • cob (fun s => ez c s r) s := by
  have h := ArtinGaloisProofs.EilenbergZilberSlant.sh_cob s r c
  rw [hcob, sh_zero s r 0 (fun _ _ => rfl)] at h
  simp only [hnil, ite_self, add_zero] at h
  have e1 : (fun r => ez c s r) = fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh s t c := funext fun t => ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle s t c
  have e2 : (fun s => ez c s r) = fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh t r c := funext fun t => ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle t r c
  rw [e1, e2]
  have hu : ((-1 : ℤ) ^ (s.length + 1)) • cob (fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh s t c) r = - cob (fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh t r c) s := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  calc cob (fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh s t c) r
      = ((-1 : ℤ) ^ (s.length + 1) * (-1) ^ (s.length + 1)) • cob (fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh s t c) r := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
    _ = ((-1 : ℤ) ^ (s.length + 1)) • (- cob (fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh t r c) s) := by rw [mul_smul, hu]
    _ = ((-1 : ℤ) ^ s.length) • cob (fun t => ArtinGaloisProofs.EilenbergZilberSlant.sh t r c) s := by
        rw [pow_succ, smul_neg, mul_neg_one, neg_smul, neg_neg]

end lists

section art
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]

theorem integ_hom {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) (f : Chain K N)
    (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) : integ f (fun t a => g (c t a)) = g (integ f c) := by
  simp [integ, Finsupp.sum, map_sum, map_zsmul]

theorem integ_add {A : Type} [AddCommGroup A] (f : Chain K N) (c d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    integ f (fun t a => c t a + d t a) = integ f c + integ f d := by
  simp [integ, Finsupp.sum, smul_add, Finset.sum_add_distrib]

theorem integ_sum {A ι : Type} [AddCommGroup A] (S : Finset ι) (f : Chain K N)
    (c : ι → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) : integ f (fun t a => ∑ j ∈ S, c j t a) = ∑ j ∈ S, integ f (c j) := by
  simp only [integ, Finsupp.sum, Finset.smul_sum]; exact Finset.sum_comm

theorem integ_congr {A : Type} [AddCommGroup A] (f : Chain K N) (c d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A)
    (h : ∀ x ∈ f.support, c x.1 x.2 = d x.1 x.2) : integ f c = integ f d := by
  unfold integ; exact Finsupp.sum_congr (fun x hx => by rw [h x hx])

theorem integ_zero {A : Type} [AddCommGroup A] (f : Chain K N) (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A)
    (h : ∀ x ∈ f.support, c x.1 x.2 = 0) : integ f c = 0 := by
  rw [integ_congr f c (fun _ _ => 0) h]; simp [integ]

theorem integ_smul_chain {A : Type} [AddCommGroup A] (m : ℤ) (f : Chain K N) (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    integ (m • f) c = m • integ f c := by
  unfold integ
  rw [Finsupp.sum_smul_index (by intro i; simp), Finsupp.smul_sum]
  simp [mul_smul]

theorem spans_mono {l l' : List (GL (Fin N) K)} (h : Spans l) (hs : ∀ γ ∈ l, γ ∈ l') : Spans l' :=
  fun x hx => h x (fun γ hγ i hi => hx γ (hs γ hγ) i hi)

def ev2 (a a' : FiniteAdelicGeneralLinear₂ K N) : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ) →+ Matrix δ δ ℂ :=
  AddMonoidHom.mk' (fun F => F a a') (fun _ _ => rfl)
def ev1 {B : Type} [AddCommGroup B] (a : FiniteAdelicGeneralLinear₂ K N) : (FiniteAdelicGeneralLinear₂ K N → B) →+ B :=
  AddMonoidHom.mk' (fun F => F a) (fun _ _ => rfl)

theorem eilenbergZilber_apply (c : Ker K N ℂ δ δ) (s r : List (GL (Fin N) K)) (a a' : FiniteAdelicGeneralLinear₂ K N) :
    ez c s r a a' = ez (fun l => c l a a') s r :=
  (eilenbergZilber_comp_addMonoidHom (ev2 a a') s r c).symm

theorem cob_apply {B : Type} [AddCommGroup B] (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → B) (l : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    cob F l a = cob (fun l => F l a) l :=
  (cob_hom (ev1 a) l F).symm

theorem shuffle_value_eq_zero_of_not_spans (c : Ker K N ℂ δ δ) (hrel : ∀ t, ¬ Spans (t.map Prod.snd) → c t = 0) (s r : List (GL (Fin N) K))
    (hr : ¬ Spans r) : ez c s r = 0 := by
  apply eilenbergZilber_eq_zero
  intro l hl
  apply hrel
  intro hs
  apply hr
  refine spans_mono hs ?_
  intro γ hγ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hγ
  exact hl p hp

variable (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))

theorem eilenbergZilber_equivariant_left {r : ℕ} {c : Ker K N ℂ δ δ} (hc : IsAbsoluteCochain V U r c) (γ : GL (Fin N) K) (s l : List (GL (Fin N) K))
    (a a' : FiniteAdelicGeneralLinear₂ K N) : ez c (s.map (γ * ·)) l (iK K N γ * a) a' * V γ = ez c s l a a' := by
  rw [show ez c (s.map (γ * ·)) l = ez c (s.map (γ * ·)) (l.map id) by rw [List.map_id], eilenbergZilber_map_map₂]
  let g : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ) →+ Matrix δ δ ℂ :=
    AddMonoidHom.mk' (fun F => F (iK K N γ * a) a' * V γ) (fun F F' => by simp [add_mul])
  change g _ = _
  rw [← eilenbergZilber_comp_addMonoidHom g, eilenbergZilber_apply]
  congr 1
  funext t
  have h := hc.left γ 1 t a a'
  simp only [map_one, one_mul] at h
  have e : (fun x : GL (Fin N) K × GL (Fin N) K => (γ, (1 : GL (Fin N) K)) * x) = Prod.map (γ * ·) id := by
    funext x; ext <;> simp
  simp only [g, AddMonoidHom.mk'_apply]
  rw [← e]; exact h

theorem eilenbergZilber_equivariant_right {r : ℕ} {c : Ker K N ℂ δ δ} (hc : IsAbsoluteCochain V U r c) (γ : GL (Fin N) K) (s l : List (GL (Fin N) K))
    (a a' : FiniteAdelicGeneralLinear₂ K N) : ez c s (l.map (γ * ·)) a (iK K N γ * a') = V γ * ez c s l a a' := by
  rw [show ez c s (l.map (γ * ·)) = ez c (s.map id) (l.map (γ * ·)) by rw [List.map_id], eilenbergZilber_map_map₂]
  let g : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ) →+ Matrix δ δ ℂ :=
    AddMonoidHom.mk' (fun F => F a (iK K N γ * a')) (fun F F' => rfl)
  let g' : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ) →+ Matrix δ δ ℂ :=
    AddMonoidHom.mk' (fun F => V γ * F a a') (fun F F' => by simp [mul_add])
  change g _ = g' _
  rw [← eilenbergZilber_comp_addMonoidHom g, ← eilenbergZilber_comp_addMonoidHom g']
  congr 1
  funext t
  have h := hc.left 1 γ t a a'
  simp only [map_one, one_mul, mul_one] at h
  have e : (fun x : GL (Fin N) K × GL (Fin N) K => ((1 : GL (Fin N) K), γ) * x) = Prod.map id (γ * ·) := by
    funext x; ext <;> simp
  simp only [g, g', AddMonoidHom.mk'_apply]
  rw [← e]; exact h

theorem shuffle_value_mul_level_right {r : ℕ} {c : Ker K N ℂ δ δ} (hc : IsAbsoluteCochain V U r c) (s l : List (GL (Fin N) K)) (a a' u : FiniteAdelicGeneralLinear₂ K N)
    (hu : u ∈ U) : ez c s l a (a' * u) = ez c s l a a' := by
  rw [eilenbergZilber_apply, eilenbergZilber_apply]
  congr 1; funext t
  have h := hc.right 1 U.one_mem u hu t a a'
  simpa using h

theorem shuffle_value_mul_level_left {r : ℕ} {c : Ker K N ℂ δ δ} (hc : IsAbsoluteCochain V U r c) (s l : List (GL (Fin N) K)) (a a' u : FiniteAdelicGeneralLinear₂ K N)
    (hu : u ∈ U) : ez c s l (a * u) a' = ez c s l a a' := by
  rw [eilenbergZilber_apply, eilenbergZilber_apply]
  congr 1; funext t
  have h := hc.right u hu 1 U.one_mem t a a'
  simpa using h

end art
end ArtinGaloisProofs.CapCoboundaryValue
