import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
section

open scoped Matrix

namespace DerivedPatching.GaussianEliminationComplex
structure SplittingOperators (A Y : Type) [CommRing A] [AddCommGroup Y] [Module A Y] (n : ℕ) where
  D : Y →ₗ[A] Y
  H : Y →ₗ[A] Y
  E : Y →ₗ[A] Y
  P : Y →ₗ[A] (Fin n → A)
  J : (Fin n → A) →ₗ[A] Y
  dd : ∀ y, D (D y) = 0
  one : ∀ y, y = D (H y) + J (P y) + E y
  hde : ∀ y, H (D (E y)) = E y
  he : ∀ y, H (E y) = 0
  hj : ∀ v, H (J v) = 0
  compCompEqZero : ∀ y, P (D (E y)) = 0
  pe : ∀ y, P (E y) = 0
  pj : ∀ v, P (J v) = v
  eh : ∀ y, E (H y) = H y

variable {A Y : Type} [CommRing A] [AddCommGroup Y] [Module A Y] {n : ℕ} (G : SplittingOperators A Y n)
namespace SplittingOperators
def I : (Fin n → A) →ₗ[A] Y := G.J - G.H ∘ₗ G.D ∘ₗ G.J
theorem I_apply (v) : G.I v = G.J v - G.H (G.D (G.J v)) := rfl
theorem hh (y) : G.H (G.H y) = 0 := by rw [← G.eh y, G.he]
theorem hdh (y) : G.H (G.D (G.H y)) = G.H y := by
  have := G.hde (G.H y); rwa [G.eh] at this
theorem ph (y) : G.P (G.H y) = 0 := by rw [← G.eh y, G.pe]
theorem projection_differential_contraction_eq_zero (y) : G.P (G.D (G.H y)) = 0 := by rw [← G.eh y, G.compCompEqZero]
theorem hi (v) : G.H (G.I v) = 0 := by simp [I_apply, G.hj, G.hh]
theorem hdi (v) : G.H (G.D (G.I v)) = 0 := by simp [I_apply, G.hdh]
theorem pi (v) : G.P (G.I v) = v := by simp [I_apply, G.pj, G.ph]
theorem ip (y) : G.I (G.P y) = y - G.D (G.H y) - G.H (G.D y) := by
  have e : G.J (G.P y) = y - G.D (G.H y) - G.E y := by
    have h := G.one y
    generalize G.D (G.H y) = a at h ⊢
    generalize G.J (G.P y) = b at h ⊢
    generalize G.E y = c at h ⊢
    subst h; abel
  simp only [I_apply, e, map_sub, G.dd, G.hde, map_zero]
  abel
noncomputable def Mx (L : Y →ₗ[A] Y) : SquareMatrix₉ n A := LinearMap.toMatrix' (G.P ∘ₗ L ∘ₗ G.I)
theorem operator_matrix_add (L L') : G.Mx (L + L') = G.Mx L + G.Mx L' := by
  simp only [Mx, ← map_add]; congr 1; ext; simp
theorem operator_matrix_sub (L L') : G.Mx (L - L') = G.Mx L - G.Mx L' := by
  simp only [Mx, ← map_sub]; congr 1; ext; simp
theorem operator_matrix_mul (L L' : Y →ₗ[A] Y) : G.Mx L * G.Mx L' =
    G.Mx (L ∘ₗ (LinearMap.id - G.D ∘ₗ G.H - G.H ∘ₗ G.D) ∘ₗ L') := by
  simp only [Mx, ← LinearMap.toMatrix'_comp]; congr 1
  apply LinearMap.ext; intro v; simp [G.ip]
theorem operator_matrix_mulVec (L v) : G.Mx L *ᵥ v = G.P (L (G.I v)) := by
  simp [Mx, LinearMap.toMatrix'_mulVec]
theorem d_mul (L : Y →ₗ[A] Y) : G.Mx G.D * G.Mx L = G.Mx (G.D ∘ₗ L) := by
  rw [operator_matrix_mul]; simp only [Mx]; congr 1
  apply LinearMap.ext; intro v; simp [G.dd, G.projection_differential_contraction_eq_zero]
theorem mul_d (L : Y →ₗ[A] Y) : G.Mx L * G.Mx G.D = G.Mx (L ∘ₗ G.D) := by
  rw [operator_matrix_mul]; simp only [Mx]; congr 1
  apply LinearMap.ext; intro v; simp [G.dd, G.hdi]
structure SplittingGrading (dg : Fin n → ℕ) (Cn : ℤ → Submodule A Y) : Prop where
  D : ∀ z, ∀ y ∈ Cn z, G.D y ∈ Cn (z + 1)
  H : ∀ z, ∀ y ∈ Cn z, G.H y ∈ Cn (z + -1)
  P : ∀ z, ∀ y ∈ Cn z, ∀ a, (dg a : ℤ) ≠ z → G.P y a = 0
  J : ∀ b, G.J (Pi.single b 1) ∈ Cn (dg b)
variable {G} {dg : Fin n → ℕ} {Cn : ℤ → Submodule A Y}
theorem incl_single_mem_degree (h : G.SplittingGrading dg Cn) (b) : G.I (Pi.single b 1) ∈ Cn (dg b) := by
  rw [I_apply]
  refine Submodule.sub_mem _ (h.J b) ?_
  have := h.H _ _ (h.D _ _ (h.J b))
  simpa using this
theorem gr (h : G.SplittingGrading dg Cn) {e : ℤ} {L : Y →ₗ[A] Y} (hL : ∀ z, ∀ y ∈ Cn z, L y ∈ Cn (z + e)) :
    RaisesDegreeBy dg e (G.Mx L) := by
  intro a b hab
  simp only [Mx, LinearMap.toMatrix'_apply]
  exact h.P _ _ (hL _ _ (incl_single_mem_degree h b)) a hab
theorem act {T : Type} [CommRing T] (s : A →+* T) (ρ : T → Y →ₗ[A] Y) (h : G.SplittingGrading dg Cn)
    (hc : ∀ f y, ρ f (G.D y) = G.D (ρ f y)) (hC : ∀ f z, ∀ y ∈ Cn z, ρ f y ∈ Cn z)
    (ha : ∀ f g, ρ (f + g) = ρ f + ρ g) (hm : ∀ f g, ρ (f * g) = ρ f ∘ₗ ρ g)
    (hs : ∀ b y, ρ (s b) y = b • y) :
    Act s (RingHom.id A) dg (G.Mx G.D) fun f => G.Mx (ρ f) := by
  have hc' : ∀ f, ρ f ∘ₗ G.D = G.D ∘ₗ ρ f := fun f => LinearMap.ext (hc f)
  have h0 : ∀ {X : SquareMatrix₉ n A}, X = 0 → IsMatrixNullHomotopic dg (G.Mx G.D) X := fun hX =>
    ⟨0, fun _ _ _ => rfl, by simp [hX]⟩
  refine ⟨⟨gr h h.D, ?_⟩, fun f => ⟨gr h (e := 0) (by simpa using hC f), ?_⟩, fun f g => h0 ?_, fun f g => ?_, fun b => h0 ?_⟩
  · rw [d_mul]; simp only [Mx]
    have : G.D ∘ₗ G.D = 0 := LinearMap.ext G.dd
    rw [this]; simp
  · rw [d_mul, mul_d, hc']
  · rw [ha, operator_matrix_add, sub_self]
  · refine ⟨G.Mx (ρ f ∘ₗ G.H ∘ₗ ρ g), gr h fun z y hy => hC _ _ _ (h.H _ _ (hC _ _ _ hy)), ?_⟩
    rw [d_mul, mul_d, hm, operator_matrix_mul, ← operator_matrix_sub, ← operator_matrix_add]
    congr 1
    apply LinearMap.ext; intro y
    simp [hc]
    abel
  · have e : G.Mx (ρ (s b)) = b • (1 : SquareMatrix₉ n A) := by
      have : ρ (s b) = b • LinearMap.id := LinearMap.ext fun y => by simp [hs]
      rw [this]; simp only [Mx]
      have e2 : G.P ∘ₗ (b • LinearMap.id) ∘ₗ G.I = b • LinearMap.id :=
        LinearMap.ext fun v => by simp [G.pi]
      rw [e2, map_smul, LinearMap.toMatrix'_id]
    rw [e]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
variable (G) in
theorem map_quotient_mulVec (𝔟 : Ideal A) (L : Y →ₗ[A] Y) (v : Fin n → A) :
    (G.Mx L).map (Ideal.Quotient.mk 𝔟) *ᵥ (fun i => Ideal.Quotient.mk 𝔟 (v i)) =
      fun i => Ideal.Quotient.mk 𝔟 (G.P (L (G.I v)) i) := by
  ext i
  have := RingHom.map_mulVec (Ideal.Quotient.mk 𝔟) (G.Mx L) v i
  rw [operator_matrix_mulVec] at this; exact this.symm
variable (G) in
theorem proj_diff_incl_proj (y) : G.P (G.D (G.I (G.P y))) = G.P (G.D y) := by
  simp [G.ip, G.dd, G.projection_differential_contraction_eq_zero]
theorem incl_mem_degree_of_support (h : G.SplittingGrading dg Cn) {j : ℕ} {v : Fin n → A} (hv : ∀ a, dg a ≠ j → v a = 0) :
    G.I v ∈ Cn j := by
  have e : v = ∑ a, v a • Pi.single a (1 : A) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases ha : dg a = j
  · subst ha; rw [map_smul]; exact Submodule.smul_mem _ _ (incl_single_mem_degree h a)
  · simp [hv a ha]
theorem ann_iff (h : G.SplittingGrading dg Cn) (𝔟 : Ideal A) (W : Submodule A Y) (hD : ∀ y ∈ W, G.D y ∈ W)
    (hH : ∀ y ∈ W, G.H y ∈ W) (hP : ∀ y ∈ W, ∀ a, G.P y a ∈ 𝔟)
    (hJ : ∀ v : Fin n → A, (∀ a, v a ∈ 𝔟) → G.J v ∈ W) (L : Y →ₗ[A] Y)
    (hLD : ∀ y, L (G.D y) = G.D (L y)) (hLW : ∀ y ∈ W, L y ∈ W) (j : ℕ) :
    KillsCohomology₃ dg ((G.Mx G.D).map (Ideal.Quotient.mk 𝔟)) ((G.Mx L).map (Ideal.Quotient.mk 𝔟)) j ↔
      ∀ y ∈ Cn j, G.D y ∈ W → ∃ g, L y - G.D g ∈ W := by
  have hI : ∀ v : Fin n → A, (∀ a, v a ∈ 𝔟) → G.I v ∈ W := fun v hv =>
    W.sub_mem (hJ v hv) (hH _ (hD _ (hJ v hv)))
  constructor
  · intro hK y hy hDy
    obtain ⟨ub, hu⟩ := hK (fun i => Ideal.Quotient.mk 𝔟 (G.P y i))
      (fun i hi => by rw [h.P _ _ hy i (by exact_mod_cast hi), map_zero])
      (by rw [map_quotient_mulVec, proj_diff_incl_proj]; funext i; exact Ideal.Quotient.eq_zero_iff_mem.2 (hP _ hDy i))
    choose u hu' using fun i => Ideal.Quotient.mk_surjective (ub i)
    obtain rfl : ub = fun i => Ideal.Quotient.mk 𝔟 (u i) := funext fun i => (hu' i).symm
    rw [map_quotient_mulVec, map_quotient_mulVec] at hu
    have hw : ∀ a, (G.P (L (G.I (G.P y))) - G.P (G.D (G.I u))) a ∈ 𝔟 := fun a =>
      Ideal.Quotient.eq.1 (congrFun hu a)
    have hDz : G.D (L y) ∈ W := hLD y ▸ hLW _ hDy
    have hw2 : ∀ a, (G.P (L y) - G.P (G.D (G.I u + L (G.H y)))) a ∈ 𝔟 := fun a => by
      have e : G.P (L y) - G.P (G.D (G.I u + L (G.H y))) =
          (G.P (L (G.I (G.P y))) - G.P (G.D (G.I u))) + G.P (L (G.H (G.D y))) := by
        simp only [G.ip, map_sub, map_add, hLD]; abel
      rw [e]; exact 𝔟.add_mem (hw a) (hP _ (hLW _ (hH _ hDy)) a)
    refine ⟨G.H (L y) + (G.I u + L (G.H y)) - G.H (G.D (G.I u + L (G.H y))), ?_⟩
    have e : L y - G.D (G.H (L y) + (G.I u + L (G.H y)) - G.H (G.D (G.I u + L (G.H y)))) =
        G.I (G.P (L y) - G.P (G.D (G.I u + L (G.H y)))) + G.H (G.D (L y)) := by
      generalize G.I u + L (G.H y) = g
      simp only [G.ip, map_sub, map_add, G.dd, map_zero]; abel
    rw [e]; exact W.add_mem (hI _ hw2) (hH _ hDz)
  · intro hA v hv hz
    choose u hu using fun i => Ideal.Quotient.mk_surjective (v i)
    obtain ⟨v', hs, rfl⟩ : ∃ v' : Fin n → A, (∀ a, dg a ≠ j → v' a = 0) ∧
        v = fun i => Ideal.Quotient.mk 𝔟 (v' i) := by
      classical
      refine ⟨fun a => if dg a = j then u a else 0, fun a ha => if_neg ha, funext fun i => ?_⟩
      by_cases hi : dg i = j
      · simp [hi, hu]
      · simp [hi, hv i hi]
    rw [map_quotient_mulVec] at hz
    have hDI : G.D (G.I v') ∈ W := by
      have e : G.I (G.P (G.D (G.I v'))) = G.D (G.I v') := by
        rw [G.ip]; simp [G.hdi, G.dd]
      rw [← e]; exact hI _ fun a => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hz a)
    obtain ⟨g, hg⟩ := hA _ (incl_mem_degree_of_support h hs) hDI
    refine ⟨fun i => Ideal.Quotient.mk 𝔟 (G.P g i), ?_⟩
    rw [map_quotient_mulVec, map_quotient_mulVec, proj_diff_incl_proj]; funext a
    exact Ideal.Quotient.eq.2 (by simpa using hP _ hg a)
end SplittingOperators
end DerivedPatching.GaussianEliminationComplex
end
section

open scoped Matrix
open Module

namespace DerivedPatching.GaussianEliminationComplex
variable {A : Type} [CommRing A] {n : ℕ} (C : Cx A) (dg : Fin n → ℕ)
abbrev TotalModule : Type := ∀ j, C.X j
def dT : ∀ j, TotalModule C →ₗ[A] C.X j
  | 0 => 0
  | j + 1 => C.d j ∘ₗ LinearMap.proj j
def TotalDifferential₂ : TotalModule C →ₗ[A] TotalModule C := LinearMap.pi (dT C)
structure Gd (ι : ℕ → Type) where
  b : ∀ j, Basis (ι j ⊕ ({i // dg i = j} ⊕ ι (j + 1))) A (C.X j)
  em : IsEmpty (ι 0)
  hb : ∀ j a, b (j + 1) (.inl a) = C.d j (b j (.inr (.inr a)))
variable {C dg} {ι : ℕ → Type} (g : Gd C dg ι)
theorem DT_succ_eq_d (y : TotalModule C) (j) : TotalDifferential₂ C y (j + 1) = C.d j (y j) := rfl
theorem totalDifferential_apply_zero (y : TotalModule C) : TotalDifferential₂ C y 0 = 0 := rfl
namespace Gd
noncomputable def h (j) : C.X (j + 1) →ₗ[A] C.X j :=
  (g.b (j + 1)).constr A (Sum.elim (fun a => g.b j (.inr (.inr a))) 0)
noncomputable def e (j) : C.X j →ₗ[A] C.X j :=
  (g.b j).constr A (Sum.elim 0 (Sum.elim 0 fun a => g.b j (.inr (.inr a))))
noncomputable def i0 (j) : (Fin n → A) →ₗ[A] C.X j :=
  ∑ s : {i // dg i = j}, (LinearMap.toSpanSingleton A _ (g.b j (.inr (.inl s)))) ∘ₗ LinearMap.proj s.1
noncomputable def q (j) : C.X j →ₗ[A] C.X j :=
  ∑ s : {i // dg i = j}, (LinearMap.toSpanSingleton A _ (g.b j (.inr (.inl s)))) ∘ₗ
    (g.b j).coord (.inr (.inl s))
noncomputable def TotalContraction : TotalModule C →ₗ[A] TotalModule C := LinearMap.pi fun j => g.h j ∘ₗ LinearMap.proj (j + 1)
def pw (L : ∀ j, C.X j →ₗ[A] C.X j) : TotalModule C →ₗ[A] TotalModule C := LinearMap.pi fun j => L j ∘ₗ LinearMap.proj j
noncomputable def PT : TotalModule C →ₗ[A] (Fin n → A) :=
  LinearMap.pi fun a => (g.b (dg a)).coord (.inr (.inl ⟨a, rfl⟩)) ∘ₗ LinearMap.proj (dg a)
noncomputable def JT : (Fin n → A) →ₗ[A] TotalModule C := LinearMap.pi g.i0
theorem pt_eq (y : TotalModule C) {a j} (hs : dg a = j) :
    g.PT y a = (g.b j).coord (.inr (.inl ⟨a, hs⟩)) (y j) := by subst hs; rfl
theorem i0_apply (j v) : g.i0 j v = ∑ s : {i // dg i = j}, v s.1 • g.b j (.inr (.inl s)) := by
  simp [i0, LinearMap.sum_apply]
theorem q_apply (j x) : g.q j x =
    ∑ s : {i // dg i = j}, (g.b j).coord (.inr (.inl s)) x • g.b j (.inr (.inl s)) := by
  simp [q, LinearMap.sum_apply]
theorem i0_pt (y : TotalModule C) (j) : g.i0 j (g.PT y) = g.q j (y j) := by
  rw [i0_apply, q_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [g.pt_eq y s.2]
theorem h_l (j a) : g.h j (g.b (j + 1) (.inl a)) = g.b j (.inr (.inr a)) := by simp [h]
theorem h_m (j s) : g.h j (g.b (j + 1) (.inr (.inl s))) = 0 := by simp [h]
theorem h_r (j a) : g.h j (g.b (j + 1) (.inr (.inr a))) = 0 := by simp [h]
theorem e_l (j a) : g.e j (g.b j (.inl a)) = 0 := by simp [e]
theorem e_m (j s) : g.e j (g.b j (.inr (.inl s))) = 0 := by simp [e]
theorem e_r (j a) : g.e j (g.b j (.inr (.inr a))) = g.b j (.inr (.inr a)) := by simp [e]
theorem q_l (j a) : g.q j (g.b j (.inl a)) = 0 := by simp [q_apply]
theorem q_r (j a) : g.q j (g.b j (.inr (.inr a))) = 0 := by simp [q_apply]
theorem q_m (j s) : g.q j (g.b j (.inr (.inl s))) = g.b j (.inr (.inl s)) := by
  classical
  rw [q_apply, Finset.sum_eq_single s (fun t _ ht => ?_) (by simp)]
  · simp
  · simp [ht]
theorem decomposition_degree_zero (x) : x = g.q 0 x + g.e 0 x := by
  have : (LinearMap.id : C.X 0 →ₗ[A] _) = g.q 0 + g.e 0 := by
    refine (g.b 0).ext ?_
    rintro (a | s | a)
    · exact (g.em.false a).elim
    · simp [q_m, e_m]
    · simp [q_r, e_r]
  exact LinearMap.congr_fun this x
theorem decomposition_degree_succ (j x) : x = C.d j (g.h j x) + g.q (j + 1) x + g.e (j + 1) x := by
  have : (LinearMap.id : C.X (j + 1) →ₗ[A] _) = C.d j ∘ₗ g.h j + g.q (j + 1) + g.e (j + 1) := by
    refine (g.b (j + 1)).ext ?_
    rintro (a | s | a)
    · simp [h_l, q_l, e_l, ← g.hb]
    · simp [h_m, q_m, e_m]
    · simp [h_r, q_r, e_r]
  exact LinearMap.congr_fun this x
theorem hde (j x) : g.h j (C.d j (g.e j x)) = g.e j x := by
  have : g.h j ∘ₗ C.d j ∘ₗ g.e j = g.e j := by
    refine (g.b j).ext ?_
    rintro (a | s | a)
    · simp [e_l]
    · simp [e_m]
    · simp [e_r, ← g.hb, h_l]
  exact LinearMap.congr_fun this x
theorem he (j x) : g.h j (g.e (j + 1) x) = 0 := by
  have : g.h j ∘ₗ g.e (j + 1) = 0 := by
    refine (g.b (j + 1)).ext ?_
    rintro (a | s | a)
    · simp [e_l]
    · simp [e_m]
    · simp [e_r, h_r]
  exact LinearMap.congr_fun this x
theorem eh (j x) : g.e j (g.h j x) = g.h j x := by
  have : g.e j ∘ₗ g.h j = g.h j := by
    refine (g.b (j + 1)).ext ?_
    rintro (a | s | a)
    · simp [h_l, e_r]
    · simp [h_m]
    · simp [h_r]
  exact LinearMap.congr_fun this x
theorem hi0 (j v) : g.h j (g.i0 (j + 1) v) = 0 := by simp [i0_apply, h_m]
theorem ce (j s x) : (g.b j).coord (.inr (.inl s)) (g.e j x) = 0 := by
  have : (g.b j).coord (.inr (.inl s)) ∘ₗ g.e j = 0 := by
    refine (g.b j).ext ?_
    rintro (a | s | a) <;> simp [e_l, e_m, e_r]
  exact LinearMap.congr_fun this x
theorem minimal_coord_differential_eq_zero (j s x) : (g.b (j + 1)).coord (.inr (.inl s)) (C.d j (g.e j x)) = 0 := by
  have : (g.b (j + 1)).coord (.inr (.inl s)) ∘ₗ C.d j ∘ₗ g.e j = 0 := by
    refine (g.b j).ext ?_
    rintro (a | s | a) <;> simp [e_l, e_m, e_r, ← g.hb]
  exact LinearMap.congr_fun this x
theorem pj (v a) : g.PT (g.JT v) a = v a := by
  classical
  rw [g.pt_eq _ rfl]
  change (g.b (dg a)).coord _ (g.i0 (dg a) v) = _
  rw [i0_apply, map_sum, Finset.sum_eq_single ⟨a, rfl⟩ (fun t _ ht => ?_) (by simp)]
  · simp
  · simp [ht.symm]
noncomputable def gs : SplittingOperators A (TotalModule C) n where
  D := TotalDifferential₂ C
  H := g.TotalContraction
  E := pw g.e
  P := g.PT
  J := g.JT
  dd y := by
    funext j
    rcases j with _ | _ | j
    · rfl
    · exact map_zero (C.d 0)
    · exact C.sq _ _
  one y := by
    funext j
    rcases j with _ | j
    · have := g.decomposition_degree_zero (y 0)
      rw [← g.i0_pt] at this
      simpa [totalDifferential_apply_zero, JT, pw] using this
    · have := g.decomposition_degree_succ j (y (j + 1))
      rw [← g.i0_pt] at this
      exact this
  hde y := by funext j; exact g.hde j _
  he y := by funext j; exact g.he j _
  hj v := by funext j; exact g.hi0 j _
  compCompEqZero y := by
    funext a
    rcases ha : dg a with _ | j
    · rw [g.pt_eq _ ha, totalDifferential_apply_zero]; simp
    · rw [g.pt_eq _ ha, DT_succ_eq_d]; exact g.minimal_coord_differential_eq_zero _ _ _
  pe y := by
    funext a
    rw [g.pt_eq _ rfl]; exact g.ce _ _ _
  pj v := funext (g.pj v)
  eh y := by funext j; exact g.eh j _
def DegreePart₃ (C : Cx A) (z : ℤ) : Submodule A (TotalModule C) where
  carrier := {y | ∀ j : ℕ, (j : ℤ) ≠ z → y j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx j hj := by simp [hx j hj]
theorem gg : g.gs.SplittingGrading dg (DegreePart₃ C) where
  D z y hy j hj := by
    rcases j with _ | j
    · rfl
    · change C.d j (y j) = 0
      rw [hy j (fun h => hj (by push_cast; omega)), map_zero]
  H z y hy j hj := by
    change g.h j (y (j + 1)) = 0
    rw [hy (j + 1) (fun h => hj (by push_cast at h; omega)), map_zero]
  P z y hy a ha := by
    change g.PT y a = 0
    rw [g.pt_eq y rfl, hy _ ha, map_zero]
  J b j hj := by
    change g.i0 j _ = 0
    rw [i0_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    have : s.1 ≠ b := fun h => hj (by rw [← s.2, h])
    simp [this]
theorem pw_mem_Cn (L : ∀ j, C.X j →ₗ[A] C.X j) (z) (y) (hy : y ∈ DegreePart₃ C z) : pw L y ∈ DegreePart₃ C z := fun j hj => by
  change L j (y j) = 0
  rw [hy j hj, map_zero]
end Gd
open Gd
theorem lin_mem {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (𝔟 : Ideal A)
    (f : M →ₗ[A] N) {x : M} (hx : x ∈ (𝔟 • ⊤ : Submodule A M)) : f x ∈ (𝔟 • ⊤ : Submodule A N) := by
  have : f x ∈ (𝔟 • ⊤ : Submodule A M).map f := ⟨x, hx, rfl⟩
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this
def Wt (C : Cx A) (𝔟 : Ideal A) : Submodule A (TotalModule C) where
  carrier := {y | ∀ j, y j ∈ (𝔟 • ⊤ : Submodule A (C.X j))}
  add_mem' ha hb j := Submodule.add_mem _ (ha j) (hb j)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx j := Submodule.smul_mem _ c (hx j)
theorem b_lift {j} {β : C.X j} (hβ : β ∈ C.B j) : ∃ g, TotalDifferential₂ C g = Pi.single j β := by
  rcases j with _ | j
  · obtain rfl : β = 0 := hβ
    exact ⟨0, by simp⟩
  · obtain ⟨c, rfl⟩ := hβ
    refine ⟨Pi.single j c, ?_⟩
    funext i
    rcases i with _ | i
    · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero j).symm]; rfl
    · rw [DT_succ_eq_d]
      by_cases hi : i = j
      · subst hi; simp
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (show i + 1 ≠ j + 1 by omega), map_zero]
theorem totalDifferential_mem_boundaries (g : TotalModule C) (j) : TotalDifferential₂ C g j ∈ C.B j := by
  rcases j with _ | j
  · exact (Submodule.mem_bot _).2 rfl
  · exact ⟨g j, rfl⟩
theorem single_w (𝔟 : Ideal A) {j} {w : C.X j} (hw : w ∈ (𝔟 • ⊤ : Submodule A (C.X j))) :
    (Pi.single j w : TotalModule C) ∈ Wt C 𝔟 := fun i => by
  by_cases hi : i = j
  · subst hi; simpa using hw
  · rw [Pi.single_eq_of_ne hi]; exact Submodule.zero_mem _
theorem single_mem_concentrated (j : ℕ) (x : C.X j) : (Pi.single j x : TotalModule C) ∈ DegreePart₃ C j := fun i hi => by
  rw [Pi.single_eq_of_ne (show i ≠ j by omega)]
theorem eq_single_of_mem_concentrated {j : ℕ} {y : TotalModule C} (hy : y ∈ DegreePart₃ C j) : y = Pi.single j (y j) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · rw [Pi.single_eq_of_ne hi, hy i (by omega)]
theorem Gd.killsCohomology_operator_matrix_iff (𝔟 : Ideal A) (L : ∀ j, C.X j →ₗ[A] C.X j)
    (hL : ∀ j x, L (j + 1) (C.d j x) = C.d j (L j x)) (j) :
    KillsCohomology₃ dg ((g.gs.Mx g.gs.D).map (Ideal.Quotient.mk 𝔟)) ((g.gs.Mx (Gd.pw L)).map (Ideal.Quotient.mk 𝔟)) j ↔
      ∀ x, C.d j x ∈ (𝔟 • ⊤ : Submodule A _) → L j x ∈ C.B j ⊔ (𝔟 • ⊤ : Submodule A _) := by
  rw [SplittingOperators.ann_iff g.gg 𝔟 (Wt C 𝔟) ?_ ?_ ?_ ?_ (Gd.pw L) ?_ ?_ j]
  · constructor
    · intro hA x hx
      obtain ⟨y, hy⟩ := hA _ (single_mem_concentrated j x) (fun i => by
        rcases i with _ | i
        · exact Submodule.zero_mem _
        · change C.d i (Pi.single j x i) ∈ _
          by_cases hi : i = j
          · subst hi; simpa using hx
          · rw [Pi.single_eq_of_ne hi, map_zero]; exact Submodule.zero_mem _)
      have h1 : (Gd.pw L (Pi.single j x) - g.gs.D y) j ∈ (𝔟 • ⊤ : Submodule A _) := hy j
      have e : (Gd.pw L (Pi.single j x) - g.gs.D y) j = L j x - TotalDifferential₂ C y j := by
        change L j (Pi.single j x j) - _ = _
        simp; rfl
      rw [e] at h1
      exact Submodule.mem_sup.2 ⟨_, totalDifferential_mem_boundaries y j, _, h1, by abel⟩
    · intro hA y hy hDy
      obtain ⟨β, hβ, w, hw, e⟩ := Submodule.mem_sup.1 (hA (y j) (by
        have := hDy (j + 1); exact this))
      obtain ⟨u, hu⟩ := b_lift hβ
      refine ⟨u, ?_⟩
      have e2 : Gd.pw L y - g.gs.D u = Pi.single j w := by
        change _ - TotalDifferential₂ C u = _
        rw [hu]
        funext i
        by_cases hi : i = j
        · subst hi
          change L i (y i) - _ = _
          simp [← e]
        · change L i (y i) - _ = _
          rw [hy i (by omega), Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]; simp
      rw [e2]; exact single_w 𝔟 hw
  · intro y hy i
    rcases i with _ | i
    · exact Submodule.zero_mem _
    · exact lin_mem 𝔟 (C.d i) (hy i)
  · intro y hy i
    exact lin_mem 𝔟 (g.h i) (hy (i + 1))
  · intro y hy a
    rw [show g.gs.P y a = _ from g.pt_eq y rfl]
    simpa using lin_mem 𝔟 ((g.b (dg a)).coord (.inr (.inl ⟨a, rfl⟩))) (hy (dg a))
  · intro v hv i
    change g.i0 i v ∈ _
    rw [g.i0_apply]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem_smul (hv _) trivial
  · intro y
    funext i
    rcases i with _ | i
    · exact map_zero (L 0)
    · exact hL i _
  · intro y hy i
    exact lin_mem 𝔟 (L i) (hy i)
end DerivedPatching.GaussianEliminationComplex
end
section

open Module

namespace DerivedPatching.GaussianEliminationComplex
section
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
theorem nil_top {I : Ideal A} {r : ℕ} (hr : I ^ r = ⊥) (N : Submodule A M)
    (h : ∀ x : M, ∃ y ∈ N, x - y ∈ (I • ⊤ : Submodule A M)) : N = ⊤ := by
  have h1 : (⊤ : Submodule A M) ≤ N ⊔ I • ⊤ := fun x _ => by
    obtain ⟨y, hy, e⟩ := h x
    exact Submodule.mem_sup.2 ⟨y, hy, _, e, by abel⟩
  have h2 : ∀ k, (⊤ : Submodule A M) ≤ N ⊔ I ^ k • ⊤ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      calc I ^ k • (⊤ : Submodule A M) ≤ I ^ k • (N ⊔ I • ⊤) := Submodule.smul_mono le_rfl h1
        _ = I ^ k • N ⊔ I ^ (k + 1) • ⊤ := by
          rw [Submodule.smul_sup, pow_succ, ← smul_eq_mul, Submodule.smul_assoc]
        _ ≤ _ := sup_le_sup_right Submodule.smul_le_right _
  have := h2 r
  rw [hr, Submodule.bot_smul, sup_bot_eq] at this
  exact eq_top_iff.2 this
theorem nil_sub {I : Ideal A} {r : ℕ} (hr : I ^ r = ⊥) {K : Submodule A M}
    (h : K ≤ I • K) : K = ⊥ := by
  have h2 : ∀ k, K ≤ I ^ k • K := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [pow_succ, ← smul_eq_mul, Submodule.smul_assoc]
      exact Submodule.smul_mono le_rfl h
  have := h2 r
  rwa [hr, Submodule.bot_smul, le_bot_iff] at this
theorem bijective_of_mod_ideal_nakayama {F X : Type} [AddCommGroup F] [Module A F] [AddCommGroup X] [Module A X]
    [Projective A X] {I : Ideal A} {r : ℕ} (hr : I ^ r = ⊥) (Φ : F →ₗ[A] X)
    (hs : ∀ x, ∃ c, x - Φ c ∈ (I • ⊤ : Submodule A X))
    (hi : ∀ c, Φ c ∈ (I • ⊤ : Submodule A X) → c ∈ (I • ⊤ : Submodule A F)) :
    Function.Bijective Φ := by
  have hsurj : Function.Surjective Φ := LinearMap.range_eq_top.1 (nil_top hr _ fun x =>
    let ⟨c, hc⟩ := hs x; ⟨Φ c, ⟨c, rfl⟩, hc⟩)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Φ LinearMap.id hsurj
  have hK : LinearMap.ker Φ = ⊥ := nil_sub hr fun c hc => by
    have hc' : Φ c = 0 := hc
    have h1 := hi c (hc' ▸ Submodule.zero_mem _)
    have h2 : c ∈ (I • ⊤ : Submodule A F).map (LinearMap.id - σ ∘ₗ Φ) := ⟨c, h1, by simp [hc']⟩
    rw [Submodule.map_smul''] at h2
    refine Submodule.smul_mono le_rfl ?_ h2
    rintro _ ⟨b, -, rfl⟩
    have := LinearMap.congr_fun hσ (Φ b)
    simp at this
    simp [this]
  exact ⟨LinearMap.ker_eq_bot.1 hK, hsurj⟩
theorem fs_mem {κ : Type} {I : Ideal A} (c : κ →₀ A) (h : ∀ a, c a ∈ I) :
    c ∈ (I • ⊤ : Submodule A (κ →₀ A)) := by
  rw [← Finsupp.sum_single c]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← Finsupp.smul_single_one]
  exact Submodule.smul_mem_smul (h a) trivial
theorem exists_basis_of_mod_ideal_nakayama {X κ : Type} [AddCommGroup X] [Module A X] [Projective A X] {I : Ideal A} {r : ℕ}
    (hr : I ^ r = ⊥) (e : κ → X)
    (hs : ∀ x, ∃ c, x - Finsupp.linearCombination A e c ∈ (I • ⊤ : Submodule A X))
    (hi : ∀ c, Finsupp.linearCombination A e c ∈ (I • ⊤ : Submodule A X) → ∀ a, c a ∈ I) :
    ∃ b : Basis κ A X, ∀ a, b a = e a :=
  have hb := bijective_of_mod_ideal_nakayama hr (Finsupp.linearCombination A e) hs fun c hc => fs_mem c (hi c hc)
  ⟨Basis.ofRepr (LinearEquiv.ofBijective _ hb).symm, fun a => by simp⟩
end
theorem vs {K : Type} [Field K] {n : ℕ} (C : Cx K) (dg : Fin n → ℕ)
    (hq : ∀ j, Nonempty (Basis {i // dg i = j} K
      (LinearMap.ker (C.d j) ⧸ (C.B j).submoduleOf (LinearMap.ker (C.d j))))) :
    ∃ (ι : ℕ → Type) (g : Gd C dg ι), ∀ j s, C.d j (g.b j (.inr (.inl s))) = 0 := by
  have hBZ : ∀ j, C.B j ≤ LinearMap.ker (C.d j) := by
    intro j
    rcases j with _ | j
    · exact bot_le
    · rintro _ ⟨x, rfl⟩; exact C.sq _ _
  let ι : ℕ → Type := fun j => Basis.ofVectorSpaceIndex K (C.B j)
  let β : ∀ j, Basis (ι j) K (C.B j) := fun j => Basis.ofVectorSpace K (C.B j)
  let bZ : ∀ j, Basis (ι j ⊕ {i // dg i = j}) K (LinearMap.ker (C.d j)) := fun j =>
    Basis.sumQuot ((β j).map (Submodule.comapSubtypeEquivOfLe (hBZ j)).symm) (hq j).some
  let bV : ∀ j, Basis ((ι j ⊕ {i // dg i = j}) ⊕ ι (j + 1)) K (C.X j) := fun j =>
    Basis.sumQuot (bZ j) ((β (j + 1)).map (LinearMap.quotKerEquivRange (C.d j)).symm)
  let b : ∀ j, Basis (ι j ⊕ ({i // dg i = j} ⊕ ι (j + 1))) K (C.X j) := fun j =>
    (bV j).reindex (Equiv.sumAssoc _ _ _)
  have h1 : ∀ j a, b j (.inl a) = (β j a : C.X j) := fun j a => by
    simp [b, bV, bZ, Basis.sumQuot_inl]
    exact (congrArg Subtype.val (Basis.sumQuot_inl _ _ a)).trans rfl
  have h2 : ∀ j s, b j (.inr (.inl s)) = (bZ j (.inr s) : C.X j) := fun j a => by
    simp [b, bV, Basis.sumQuot_inl]
  have key : ∀ j (r : LinearMap.range (C.d j)) (v : C.X j), Submodule.Quotient.mk v =
      (LinearMap.quotKerEquivRange (C.d j)).symm r → C.d j v = r := fun j r v e => by
    have e2 := congrArg (LinearMap.quotKerEquivRange (C.d j)) e
    rw [LinearEquiv.apply_symm_apply] at e2
    rw [← e2]; rfl
  have h3 : ∀ j a, C.d j (b j (.inr (.inr a))) = (β (j + 1) a : C.X (j + 1)) := fun j a => by
    have e0 : b j (.inr (.inr a)) = bV j (.inr a) := by simp [b]
    rw [e0]
    exact key j (β (j + 1) a) _ ((Basis.sumQuot_inr _ _ _).trans (Basis.map_apply _ _ _))
  refine ⟨ι, ⟨b, ⟨fun a => (β 0).ne_zero a (Subtype.ext ((Submodule.mem_bot _).1 (β 0 a).2))⟩, ?_⟩, ?_⟩
  · intro j a; rw [h1, h3]
  · intro j s
    exact (h2 j s) ▸ (bZ j (.inr s)).2
end DerivedPatching.GaussianEliminationComplex
end
section

open Module
open scoped Matrix

namespace DerivedPatching.GaussianEliminationComplex
variable {A : Type} [CommRing A] {n : ℕ} {dg : Fin n → ℕ} {ι : ℕ → Type}
def fam (C : Cx A) (em : IsEmpty (ι 0)) (m : ∀ j, {i // dg i = j} → C.X j) (w : ∀ j, ι (j + 1) → C.X j) :
    ∀ j, (ι j ⊕ ({i // dg i = j} ⊕ ι (j + 1))) → C.X j
  | 0 => Sum.elim (fun a => (em.false a).elim) (Sum.elim (m 0) (w 0))
  | j + 1 => Sum.elim (fun a => C.d j (w j a)) (Sum.elim (m (j + 1)) (w (j + 1)))
theorem fam_m (C : Cx A) (em : IsEmpty (ι 0)) (m : ∀ j, {i // dg i = j} → C.X j) (w : ∀ j, ι (j + 1) → C.X j) (j s) : fam C em m w j (.inr (.inl s)) = m j s := by
  cases j <;> rfl
theorem fam_w (C : Cx A) (em : IsEmpty (ι 0)) (m : ∀ j, {i // dg i = j} → C.X j) (w : ∀ j, ι (j + 1) → C.X j) (j a) : fam C em m w j (.inr (.inr a)) = w j a := by
  cases j <;> rfl
theorem exists_adapted_bases_of_family {C : Cx A} (em : IsEmpty (ι 0)) (m : ∀ j, {i // dg i = j} → C.X j) (w : ∀ j, ι (j + 1) → C.X j)
    [∀ j, Projective A (C.X j)] {I : Ideal A} {r : ℕ} (hr : I ^ r = ⊥)
    (hs : ∀ j x, ∃ c, x - Finsupp.linearCombination A (fam C em m w j) c ∈ (I • ⊤ : Submodule A (C.X j)))
    (hi : ∀ j c, Finsupp.linearCombination A (fam C em m w j) c ∈ (I • ⊤ : Submodule A (C.X j)) → ∀ a, c a ∈ I) :
    ∃ g : Gd C dg ι, ∀ j a, g.b j a = fam C em m w j a := by
  choose b hb using fun j => exists_basis_of_mod_ideal_nakayama hr (fam C em m w j) (hs j) (hi j)
  exact ⟨⟨b, em, fun j a => by rw [hb, hb, fam_w]; rfl⟩, hb⟩
theorem rel_lc {κ X X' : Type} [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A X']
    (e : κ → X) (e' : κ → X') (R : Submodule A (X × X')) (h : ∀ a, (e a, e' a) ∈ R) (c : κ →₀ A) :
    (Finsupp.linearCombination A e c, Finsupp.linearCombination A e' c) ∈ R := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact R.zero_mem
  | add f g hf hg => simp only [map_add]; exact R.add_mem hf hg
  | single a b => simp only [Finsupp.linearCombination_single]; exact R.smul_mem b (h a)
theorem rel_lift {κ X X' N N' : Type} [AddCommGroup X] [Module A X] [AddCommGroup X'] [Module A X']
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] {𝔩 : Ideal A}
    (b : Basis κ A X) (b' : Basis κ A X') (R : Submodule A (X × X')) (hb : ∀ a, (b a, b' a) ∈ R)
    (h0 : ∀ y, ((0 : X), y) ∈ R → y ∈ (𝔩 • ⊤ : Submodule A X')) (L : X →ₗ[A] N) (L' : X' →ₗ[A] N')
    (R' : Submodule A (N × N')) (h0' : ∀ y ∈ (𝔩 • ⊤ : Submodule A N'), ((0 : N), y) ∈ R')
    (hL : ∀ a, (L (b a), L' (b' a)) ∈ R') (x y) (hxy : (x, y) ∈ R) : (L x, L' y) ∈ R' := by
  have e1 : Finsupp.linearCombination A b (b.repr x) = x := b.linearCombination_repr x
  have h1 := rel_lc b b' R hb (b.repr x)
  rw [e1] at h1
  have h2 := rel_lc b b' (R'.comap (L.prodMap L')) hL (b.repr x)
  rw [e1] at h2
  have h3 := h0 _ (by simpa using R.sub_mem hxy h1)
  have h4 := R'.add_mem h2 (h0' _ (lin_mem 𝔩 L' h3))
  simpa using h4
structure Rl (Ct Cf : Cx A) (𝔩 : Ideal A) (R : ∀ j, Submodule A (Ct.X j × Cf.X j)) : Prop where
  l : ∀ j x, ∃ y, (x, y) ∈ R j
  r : ∀ j y, ∃ x, (x, y) ∈ R j
  d : ∀ j x y, (x, y) ∈ R j → (Ct.d j x, Cf.d j y) ∈ R (j + 1)
  z : ∀ j x y, (x, y) ∈ R j → (x ∈ (𝔩 • ⊤ : Submodule A (Ct.X j)) ↔ y ∈ (𝔩 • ⊤ : Submodule A (Cf.X j)))
  o : ∀ j y, y ∈ (𝔩 • ⊤ : Submodule A (Cf.X j)) → (0, y) ∈ R j
variable {Ct Cf : Cx A} {𝔩 : Ideal A} {R : ∀ j, Submodule A (Ct.X j × Cf.X j)}
theorem tr (hR : Rl Ct Cf 𝔩 R) [∀ j, Projective A (Cf.X j)] {r : ℕ} (hr : 𝔩 ^ r = ⊥) (g : Gd Ct dg ι) :
    ∃ g' : Gd Cf dg ι, ∀ j a, (g.b j a, g'.b j a) ∈ R j := by
  choose m hm using fun j s => hR.l j (g.b j (.inr (.inl s)))
  choose w hw using fun j a => hR.l j (g.b j (.inr (.inr a)))
  have hf : ∀ j a, (g.b j a, fam Cf g.em m w j a) ∈ R j := by
    intro j a
    rcases a with a | s | a
    · rcases j with _ | j
      · exact (g.em.false a).elim
      · change (_, Cf.d j (w j a)) ∈ _
        rw [g.hb]; exact hR.d _ _ _ (hw j a)
    · rw [fam_m]; exact hm j s
    · rw [fam_w]; exact hw j a
  refine Exists.imp (fun g' hg' j a => ?_) (exists_adapted_bases_of_family (dg := dg) g.em m w hr ?_ ?_)
  · rw [hg']; exact hf j a
  · intro j y
    obtain ⟨x, hx⟩ := hR.r j y
    refine ⟨(g.b j).repr x, ?_⟩
    have h1 := rel_lc _ _ (R j) (hf j) ((g.b j).repr x)
    rw [(g.b j).linearCombination_repr] at h1
    have h2 := (R j).sub_mem hx h1
    simp only [Prod.mk_sub_mk, sub_self] at h2
    exact (hR.z j _ _ h2).1 (Submodule.zero_mem _)
  · intro j c hc a
    have h1 := rel_lc _ _ (R j) (hf j) c
    have h2 := (hR.z j _ _ h1).2 hc
    simpa using lin_mem 𝔩 ((g.b j).coord a) h2
def TotalRelation (R : ∀ j, Submodule A (Ct.X j × Cf.X j)) (y : TotalModule Ct) (y' : TotalModule Cf) : Prop := ∀ j, (y j, y' j) ∈ R j
variable {g : Gd Ct dg ι} {g' : Gd Cf dg ι}
theorem totalRelation_totalDifferential (hR : Rl Ct Cf 𝔩 R) {y y'} (h : TotalRelation R y y') : TotalRelation R (TotalDifferential₂ Ct y) (TotalDifferential₂ Cf y') := fun j => by
  rcases j with _ | j
  · exact (R 0).zero_mem
  · exact hR.d _ _ _ (h j)
theorem totalRelation_homotopy (hR : Rl Ct Cf 𝔩 R) (hg : ∀ j a, (g.b j a, g'.b j a) ∈ R j) {y y'} (h : TotalRelation R y y') :
    TotalRelation R (g.TotalContraction y) (g'.TotalContraction y') := fun j => by
  refine rel_lift (𝔩 := 𝔩) (g.b (j + 1)) (g'.b (j + 1)) (R (j + 1)) (hg _)
    (fun y h => (hR.z _ _ _ h).1 (Submodule.zero_mem _)) (g.h j) (g'.h j) (R j) (hR.o j) ?_ _ _ (h (j + 1))
  rintro (a | s | a)
  · rw [g.h_l, g'.h_l]; exact hg _ _
  · rw [g.h_m, g'.h_m]; exact (R j).zero_mem
  · rw [g.h_r, g'.h_r]; exact (R j).zero_mem
theorem totalRelation_basis_inclusion (hg : ∀ j a, (g.b j a, g'.b j a) ∈ R j) (v) : TotalRelation R (g.JT v) (g'.JT v) := fun j => by
  change (g.i0 j v, g'.i0 j v) ∈ R j
  rw [g.i0_apply, g'.i0_apply]
  have h1 := Submodule.sum_mem (R j) (t := Finset.univ)
    (f := fun s : {i // dg i = j} => (v s.1 • g.b j (.inr (.inl s)), v s.1 • g'.b j (.inr (.inl s))))
    fun s _ => (R j).smul_mem (v s.1) (hg j (.inr (.inl s)))
  convert h1 using 1
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
theorem totalRelation_inclusion (hR : Rl Ct Cf 𝔩 R) (hg : ∀ j a, (g.b j a, g'.b j a) ∈ R j) (v) :
    TotalRelation R (g.gs.I v) (g'.gs.I v) := fun j =>
  (R j).sub_mem (totalRelation_basis_inclusion hg v j) (totalRelation_homotopy hR hg (totalRelation_totalDifferential hR (totalRelation_basis_inclusion hg v)) j)
theorem projection_sub_mem_of_totalRelation (hR : Rl Ct Cf 𝔩 R) (hg : ∀ j a, (g.b j a, g'.b j a) ∈ R j) {y y'} (h : TotalRelation R y y') (a) :
    g.gs.P y a - g'.gs.P y' a ∈ 𝔩 := by
  rw [show g.gs.P y a = _ from g.pt_eq y rfl, show g'.gs.P y' a = _ from g'.pt_eq y' rfl]
  have := rel_lift (𝔩 := 𝔩) (g.b (dg a)) (g'.b (dg a)) (R _) (hg _)
    (fun y h => (hR.z _ _ _ h).1 (Submodule.zero_mem _)) ((g.b (dg a)).coord (.inr (.inl ⟨a, rfl⟩)))
    ((g'.b (dg a)).coord (.inr (.inl ⟨a, rfl⟩)))
    (Submodule.comap (LinearMap.fst A A A - LinearMap.snd A A A) (𝔩 : Submodule A A))
    (fun y hy => by simpa using hy) (fun c => by simp) _ _ (h (dg a))
  simpa using this
theorem operator_matrix_map_mk_eq_of_totalRelation (hR : Rl Ct Cf 𝔩 R) (hg : ∀ j a, (g.b j a, g'.b j a) ∈ R j) {L L'}
    (hL : ∀ y y', TotalRelation R y y' → TotalRelation R (L y) (L' y')) :
    (g.gs.Mx L).map (Ideal.Quotient.mk 𝔩) = (g'.gs.Mx L').map (Ideal.Quotient.mk 𝔩) := by
  ext a b
  simp only [Matrix.map_apply, SplittingOperators.Mx, LinearMap.toMatrix'_apply]
  exact Ideal.Quotient.eq.2 (projection_sub_mem_of_totalRelation hR hg (hL _ _ (totalRelation_inclusion hR hg _)) a)
end DerivedPatching.GaussianEliminationComplex
end
section

open Module

namespace DerivedPatching.GaussianEliminationComplex
section
variable {A T : Type} [CommRing A] [CommRing T]
abbrev toA (C : Cx T) (s : A →+* T) : Cx A where
  X := C.X
  addCommGroup₂ := C.addCommGroup₂
  mod _ := Module.compHom _ s
  d j :=
    letI := Module.compHom (C.X j) s
    letI := Module.compHom (C.X (j + 1)) s
    { toFun := C.d j, map_add' := map_add _, map_smul' := fun a x => map_smul (C.d j) (s a) x }
  sq := C.sq
variable (C : Cx T) (s : A →+* T)
theorem mem_smul (𝔟 : Ideal A) {j} (x : C.X j) : x ∈ (𝔟.map s • ⊤ : Submodule T (C.X j)) ↔
    x ∈ (𝔟 • ⊤ : Submodule A ((toA C s).X j)) := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun t ht y _ => ?_) (fun _ _ => Submodule.add_mem _)
    refine Submodule.span_induction (p := fun t _ => ∀ y : C.X j, t • y ∈ (𝔟 • ⊤ : Submodule A ((toA C s).X j)))
      ?_ ?_ ?_ ?_ ht y
    · rintro _ ⟨a, ha, rfl⟩ y
      exact Submodule.smul_mem_smul (M := (toA C s).X j) ha trivial
    · intro y; rw [zero_smul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb y; rw [add_smul]; exact Submodule.add_mem _ (ha y) (hb y)
    · intro c a _ ha y
      rw [smul_eq_mul, mul_comm, mul_smul]; exact ha _
  · intro hx
    refine Submodule.smul_induction_on (M := (toA C s).X j)
      (p := fun z : C.X j => z ∈ (𝔟.map s • ⊤ : Submodule T (C.X j))) hx (fun a ha y _ => ?_)
      (fun _ _ => Submodule.add_mem _)
    exact Submodule.smul_mem_smul (M := C.X j) (Ideal.mem_map_of_mem s ha) trivial
theorem mem_B {j} (x : C.X j) : x ∈ C.B j ↔ x ∈ (toA C s).B j := by
  rcases j with _ | j
  · exact Iff.rfl
  · constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨y, rfl⟩
theorem sup_iff (𝔟 : Ideal A) {j} (x : C.X j) : x ∈ C.B j ⊔ (𝔟.map s • ⊤ : Submodule T (C.X j)) ↔
    x ∈ (toA C s).B j ⊔ (𝔟 • ⊤ : Submodule A ((toA C s).X j)) := by
  simp only [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨y, (mem_B C s y).1 hy, z, (mem_smul C s 𝔟 z).1 hz, e⟩
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨y, (mem_B C s y).2 hy, z, (mem_smul C s 𝔟 z).2 hz, e⟩
end
section
variable {A : Type} [CommRing A]
def barC (C : Cx A) (𝔪 : Ideal A) : Cx (A ⧸ 𝔪) where
  X j := C.X j ⧸ (𝔪 • ⊤ : Submodule A (C.X j))
  d j :=
    { toFun := Submodule.mapQ (𝔪 • ⊤) (𝔪 • ⊤) (C.d j) fun _ hx => Submodule.mem_comap.2 (lin_mem 𝔪 (C.d j) hx)
      map_add' := map_add _
      map_smul' := by
        intro c x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact congrArg (Submodule.Quotient.mk (p := (𝔪 • ⊤ : Submodule A (C.X (j + 1))))) (map_smul (C.d j) a y) }
  sq j x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg (Submodule.Quotient.mk (p := (𝔪 • ⊤ : Submodule A (C.X (j + 2))))) (C.sq j y) |>.trans rfl
variable (C : Cx A) (𝔪 : Ideal A)
def classModIdeal {j} (x : C.X j) : (barC C 𝔪).X j := Submodule.Quotient.mk x
theorem reduction_d_comm {j} (x : C.X j) : (barC C 𝔪).d j (classModIdeal C 𝔪 x) = classModIdeal C 𝔪 (C.d j x) := rfl
theorem classModIdeal_surjective (j) : Function.Surjective (classModIdeal C 𝔪 (j := j)) := Submodule.Quotient.mk_surjective _
theorem classModIdeal_eq_zero_iff {j} (x : C.X j) : classModIdeal C 𝔪 x = 0 ↔ x ∈ (𝔪 • ⊤ : Submodule A (C.X j)) :=
  Submodule.Quotient.mk_eq_zero _
theorem classModIdeal_sub {j} (x y : C.X j) : classModIdeal C 𝔪 (x - y) = classModIdeal C 𝔪 x - classModIdeal C 𝔪 y := rfl
theorem classModIdeal_add {j} (x y : C.X j) : classModIdeal C 𝔪 (x + y) = classModIdeal C 𝔪 x + classModIdeal C 𝔪 y := rfl
theorem classModIdeal_smul {j} (a : A) (x : C.X j) : classModIdeal C 𝔪 (a • x) = Ideal.Quotient.mk 𝔪 a • classModIdeal C 𝔪 x := rfl
theorem classModIdeal_mem_boundaries_iff {j} (x : C.X j) : classModIdeal C 𝔪 x ∈ (barC C 𝔪).B j ↔ x ∈ C.B j ⊔ (𝔪 • ⊤ : Submodule A (C.X j)) := by
  rcases j with _ | j
  · change classModIdeal C 𝔪 x ∈ (⊥ : Submodule _ _) ↔ x ∈ (⊥ : Submodule A _) ⊔ _
    rw [Submodule.mem_bot, bot_sup_eq, classModIdeal_eq_zero_iff]
  · constructor
    · rintro ⟨y, e⟩
      obtain ⟨y, rfl⟩ := classModIdeal_surjective C 𝔪 _ y
      rw [reduction_d_comm, ← sub_eq_zero, ← classModIdeal_sub, classModIdeal_eq_zero_iff] at e
      exact Submodule.mem_sup.2 ⟨_, ⟨y, rfl⟩, -(C.d j y - x), Submodule.neg_mem _ e, by abel⟩
    · intro h
      obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 h
      refine ⟨classModIdeal C 𝔪 y, ?_⟩
      rw [reduction_d_comm, classModIdeal_add, (classModIdeal_eq_zero_iff C 𝔪 z).2 hz, add_zero]
theorem classModIdeal_linearCombination {j κ} (e : κ → C.X j) (c : κ →₀ A) :
    classModIdeal C 𝔪 (Finsupp.linearCombination A e c) =
      Finsupp.linearCombination (A ⧸ 𝔪) (fun a => classModIdeal C 𝔪 (e a))
        (c.mapRange (Ideal.Quotient.mk 𝔪) (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp; rfl
  | add f g hf hg => simp only [map_add, classModIdeal_add, hf, hg, Finsupp.mapRange_add (map_add _)]
  | single a b => simp [classModIdeal_smul]
variable {n : ℕ} {dg : Fin n → ℕ} {ι : ℕ → Type}
theorem lift_bar [∀ j, Projective A (C.X j)] {r : ℕ} (hr : 𝔪 ^ r = ⊥) (g : Gd (barC C 𝔪) dg ι) :
    ∃ g' : Gd C dg ι, ∀ j a, classModIdeal C 𝔪 (g'.b j a) = g.b j a := by
  choose m hm using fun j s => classModIdeal_surjective C 𝔪 j (g.b j (.inr (.inl s)))
  choose w hw using fun j a => classModIdeal_surjective C 𝔪 j (g.b j (.inr (.inr a)))
  have hf : ∀ j a, classModIdeal C 𝔪 (fam C g.em m w j a) = g.b j a := by
    intro j a
    rcases a with a | s | a
    · rcases j with _ | j
      · exact (g.em.false a).elim
      · change classModIdeal C 𝔪 (C.d j (w j a)) = _
        rw [g.hb, ← hw, reduction_d_comm]
    · rw [fam_m]; exact hm j s
    · rw [fam_w]; exact hw j a
  have hf' : ∀ j, (fun a => classModIdeal C 𝔪 (fam C g.em m w j a)) = g.b j := fun j => funext (hf j)
  refine Exists.imp (fun g' hg' j a => ?_) (exists_adapted_bases_of_family (dg := dg) g.em m w hr ?_ ?_)
  · rw [hg']; exact hf j a
  · intro j x
    obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective (Ideal.Quotient.mk 𝔪) (map_zero _)
      Ideal.Quotient.mk_surjective ((g.b j).repr (classModIdeal C 𝔪 x))
    refine ⟨c, ?_⟩
    rw [← classModIdeal_eq_zero_iff, classModIdeal_sub, classModIdeal_linearCombination, hf', hc, (g.b j).linearCombination_repr, sub_self]
  · intro j c hc a
    rw [← classModIdeal_eq_zero_iff, classModIdeal_linearCombination, hf'] at hc
    have h1 := congrArg (g.b j).repr hc
    rw [(g.b j).repr_linearCombination, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using DFunLike.congr_fun h1 a)
end
end DerivedPatching.GaussianEliminationComplex
end
section

open Module

namespace DerivedPatching.GaussianEliminationComplex
theorem equiv_of {Z H Q : Type} (p : Z → H) (φ : Z → Q) (hp : Function.Surjective p)
    (hφ : Function.Surjective φ) (h : ∀ z z', p z = p z' ↔ φ z = φ z') : Nonempty (H ≃ Q) :=
  ⟨Equiv.ofBijective (φ ∘ Function.surjInv hp)
    ⟨fun a b e => by
      have := (h _ _).2 e
      rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at this,
     fun q => by
      obtain ⟨z, rfl⟩ := hφ q
      exact ⟨p z, (h _ _).1 (Function.surjInv_eq hp _)⟩⟩⟩
variable {A T : Type} [CommRing A] [CommRing T] (C : Cx T) (s : A →+* T)
theorem card_Q (𝔪 : Ideal A) (j) : Nonempty (C.H (𝔪.map s) j ≃
    (LinearMap.ker ((barC (toA C s) 𝔪).d j) ⧸
      ((barC (toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((barC (toA C s) 𝔪).d j)))) := by
  have hZ : ∀ z : C.Z (𝔪.map s) j, classModIdeal (toA C s) 𝔪 z.1 ∈ LinearMap.ker ((barC (toA C s) 𝔪).d j) := fun z => by
    rw [LinearMap.mem_ker, reduction_d_comm]
    exact (classModIdeal_eq_zero_iff _ _ _).2 ((mem_smul C s 𝔪 _).1 z.2)
  refine equiv_of Submodule.Quotient.mk (fun z => Submodule.Quotient.mk ⟨classModIdeal (toA C s) 𝔪 z.1, hZ z⟩)
    (Submodule.Quotient.mk_surjective _) ?_ ?_
  · intro q
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := classModIdeal_surjective (toA C s) 𝔪 j v
    rw [LinearMap.mem_ker, reduction_d_comm, classModIdeal_eq_zero_iff] at hv
    exact ⟨⟨x, (mem_smul C s 𝔪 _).2 hv⟩, rfl⟩
  · intro z z'
    rw [Submodule.Quotient.eq, Submodule.Quotient.eq]
    change (z.1 - z'.1) ∈ C.B j ⊔ _ ↔ classModIdeal (toA C s) 𝔪 (z.1 - z'.1) ∈ (barC (toA C s) 𝔪).B j
    rw [classModIdeal_mem_boundaries_iff, sup_iff]
theorem exists_basis_cohomology_mod_ideal (𝔪 : Ideal A) [𝔪.IsMaximal] [Finite A] {n : ℕ} (dg : Fin n → ℕ) (j)
    (hf : Finite (C.H (𝔪.map s) j))
    (hc : Nat.card (C.H (𝔪.map s) j) = Nat.card (A ⧸ 𝔪) ^ (Finset.univ.filter fun i => dg i = j).card) :
    Nonempty (Basis {i // dg i = j} (A ⧸ 𝔪) (LinearMap.ker ((barC (toA C s) 𝔪).d j) ⧸
      ((barC (toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((barC (toA C s) 𝔪).d j)))) := by
  let := Ideal.Quotient.field 𝔪
  obtain ⟨e⟩ := card_Q C s 𝔪 j
  have : Finite (LinearMap.ker ((barC (toA C s) 𝔪).d j) ⧸
      ((barC (toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((barC (toA C s) 𝔪).d j))) := Finite.of_equiv _ e
  let := Fintype.ofFinite (LinearMap.ker ((barC (toA C s) 𝔪).d j) ⧸
      ((barC (toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((barC (toA C s) 𝔪).d j)))
  have : Finite (A ⧸ 𝔪) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let := Fintype.ofFinite (A ⧸ 𝔪)
  have h1 := Module.card_eq_pow_finrank (K := A ⧸ 𝔪) (V := LinearMap.ker ((barC (toA C s) 𝔪).d j) ⧸
      ((barC (toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((barC (toA C s) 𝔪).d j)))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1] at hc
  have h2 := Nat.pow_right_injective (Fintype.one_lt_card (α := A ⧸ 𝔪)) hc
  have h3 : Fintype.card {i // dg i = j} = Module.finrank (A ⧸ 𝔪) (LinearMap.ker ((barC (toA C s) 𝔪).d j) ⧸
      ((barC (toA C s) 𝔪).B j).submoduleOf (LinearMap.ker ((barC (toA C s) 𝔪).d j))) := by
    rw [h2, Fintype.card_subtype]
  exact ⟨(Module.finBasisOfFinrankEq _ _ rfl).reindex (Fintype.equivFinOfCardEq h3).symm⟩
theorem proj_of {j} (hf : ∃ (ι : Type) (u : C.X j ≃+ (ι →₀ A)), ∀ a v, u (s a • v) = a • u v) :
    Projective A ((toA C s).X j) := by
  obtain ⟨ι, u, hu⟩ := hf
  let e : (toA C s).X j ≃ₗ[A] (ι →₀ A) := { u with map_smul' := hu }
  exact Module.Projective.of_equiv e.symm
def rho (f : T) (j) : (toA C s).X j →ₗ[A] (toA C s).X j where
  toFun x := (f • (x : C.X j) : C.X j)
  map_add' := smul_add (M := T) (A := C.X j) f
  map_smul' a x := smul_comm (M := T) (N := T) (α := C.X j) f (s a) x
theorem rho_d (f : T) (j x) : rho C s f (j + 1) ((toA C s).d j x) = (toA C s).d j (rho C s f j x) :=
  (map_smul (C.d j) f x).symm
variable {n : ℕ} {dg : Fin n → ℕ} {ι : ℕ → Type} (g : Gd (toA C s) dg ι)
theorem act_k : Act s (RingHom.id A) dg (g.gs.Mx g.gs.D) fun f => g.gs.Mx (Gd.pw (rho C s f)) := by
  refine SplittingOperators.act s _ g.gg (fun f y => ?_) (fun f z y hy => Gd.pw_mem_Cn _ z y hy) (fun f f' => ?_) (fun f f' => ?_) (fun b y => ?_)
  · funext j
    rcases j with _ | j
    · exact smul_zero (A := C.X 0) f
    · exact rho_d C s f j _
  · exact LinearMap.ext fun y => funext fun j => add_smul (M := C.X j) f f' (y j)
  · exact LinearMap.ext fun y => funext fun j => mul_smul (β := C.X j) f f' (y j)
  · rfl
theorem ann_k (𝔟 : Ideal A) (j) :
    Ann (Ideal.Quotient.mk 𝔟) dg (g.gs.Mx g.gs.D) (fun f => g.gs.Mx (Gd.pw (rho C s f))) j =
      C.QuotientCohomologyAnnihilator (𝔟.map s) j := by
  ext f
  change KillsCohomology₃ _ _ _ _ ↔ _
  rw [g.killsCohomology_operator_matrix_iff 𝔟 _ (rho_d C s f)]
  constructor
  · intro h v hv
    exact (sup_iff C s 𝔟 _).2 (h v ((mem_smul C s 𝔟 _).1 hv))
  · intro h v hv
    exact (sup_iff C s 𝔟 _).1 (h v ((mem_smul C s 𝔟 _).2 hv))
def CorrespondenceOfIsoModIdeal {C' : Cx T} (𝔩 : Ideal A)
    (u : ∀ j, (C.X j ⧸ (𝔩.map s • ⊤ : Submodule T (C.X j))) ≃ₗ[T] (C'.X j ⧸ (𝔩.map s • ⊤ : Submodule T (C'.X j)))) (j) :
    Submodule A ((toA C s).X j × (toA C' s).X j) where
  carrier := {p | u j (Submodule.Quotient.mk (p.1 : C.X j)) = Submodule.Quotient.mk (p.2 : C'.X j)}
  add_mem' {a b} ha hb := by
    have := congrArg₂ (· + ·) ha hb
    simpa [← map_add, ← Submodule.Quotient.mk_add] using this
  zero_mem' := by
    change u j (Submodule.Quotient.mk (0 : C.X j)) = Submodule.Quotient.mk (0 : C'.X j)
    simp
  smul_mem' a p hp := by
    change u j (Submodule.Quotient.mk (s a • (p.1 : C.X j))) = Submodule.Quotient.mk (s a • (p.2 : C'.X j))
    rw [Submodule.Quotient.mk_smul, map_smul, Submodule.Quotient.mk_smul]
    exact congrArg (s a • ·) hp
variable {C' : Cx T} {𝔩 : Ideal A}
  {u : ∀ j, (C.X j ⧸ (𝔩.map s • ⊤ : Submodule T (C.X j))) ≃ₗ[T] (C'.X j ⧸ (𝔩.map s • ⊤ : Submodule T (C'.X j)))}
theorem isCorrespondenceIsoModIdeal_of_iso (hu : ∀ j v v', u j (Submodule.Quotient.mk v) = Submodule.Quotient.mk v' →
      u (j + 1) (Submodule.Quotient.mk (C.d j v)) = Submodule.Quotient.mk (C'.d j v')) :
    Rl (toA C s) (toA C' s) 𝔩 (CorrespondenceOfIsoModIdeal C s 𝔩 u) where
  l j x := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (u j (Submodule.Quotient.mk (x : C.X j)))
    exact ⟨y, hy.symm⟩
  r j y := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((u j).symm (Submodule.Quotient.mk (y : C'.X j)))
    refine ⟨x, ?_⟩
    change u j (Submodule.Quotient.mk (x : C.X j)) = _
    rw [hx]; simp
  d j x y h := hu j x y h
  z j x y h := by
    have h' : u j (Submodule.Quotient.mk (x : C.X j)) = Submodule.Quotient.mk (y : C'.X j) := h
    rw [← mem_smul C s 𝔩, ← mem_smul C' s 𝔩, ← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero, ← h']
    simp
  o j y hy := by
    change u j (Submodule.Quotient.mk (0 : C.X j)) = Submodule.Quotient.mk (y : C'.X j)
    rw [(Submodule.Quotient.mk_eq_zero _).2 ((mem_smul C' s 𝔩 _).2 hy)]
    simp
theorem correspondenceOfIsoModIdeal_action_mem (f : T) {j x y} (h : (x, y) ∈ CorrespondenceOfIsoModIdeal C s 𝔩 u j) :
    (rho C s f j x, rho C' s f j y) ∈ CorrespondenceOfIsoModIdeal C s 𝔩 u j := by
  have h' : u j (Submodule.Quotient.mk (x : C.X j)) = Submodule.Quotient.mk (y : C'.X j) := h
  change u j (Submodule.Quotient.mk (f • (x : C.X j))) = Submodule.Quotient.mk (f • (y : C'.X j))
  rw [Submodule.Quotient.mk_smul, map_smul, Submodule.Quotient.mk_smul, h']
end DerivedPatching.GaussianEliminationComplex
end
section

open Module

namespace DerivedPatching.GaussianEliminationComplex
theorem min_of {A : Type} [CommRing A] {n : ℕ} {dg : Fin n → ℕ} {ι : ℕ → Type} {C : Cx A} (g : Gd C dg ι)
    (𝔪 : Ideal A) (hz : ∀ j s, C.d j (g.b j (.inr (.inl s))) ∈ (𝔪 • ⊤ : Submodule A (C.X (j + 1)))) (a b) :
    g.gs.Mx g.gs.D a b ∈ 𝔪 := by
  simp only [SplittingOperators.Mx, LinearMap.toMatrix'_apply]
  generalize (Pi.single b 1 : Fin n → A) = v
  have e : g.gs.P (g.gs.D (g.gs.I v)) = g.gs.P (g.gs.D (g.gs.J v)) := by simp [SplittingOperators.I_apply, g.gs.projection_differential_contraction_eq_zero]
  change g.gs.P (g.gs.D (g.gs.I v)) a ∈ 𝔪
  rw [e, show g.gs.P _ a = _ from g.pt_eq _ rfl]
  have h : ∀ m, TotalDifferential₂ C (g.JT v) m ∈ (𝔪 • ⊤ : Submodule A (C.X m)) := by
    intro m
    rcases m with _ | j
    · exact Submodule.zero_mem _
    · rw [DT_succ_eq_d]
      change C.d j (g.i0 j v) ∈ _
      rw [g.i0_apply, map_sum]
      exact Submodule.sum_mem _ fun s _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hz j s)
  change (g.b (dg a)).coord (.inr (.inl ⟨a, rfl⟩)) (TotalDifferential₂ C (g.JT v) (dg a)) ∈ 𝔪
  simpa using lin_mem 𝔪 ((g.b (dg a)).coord (.inr (.inl ⟨a, rfl⟩))) (h (dg a))
end DerivedPatching.GaussianEliminationComplex

open DerivedPatching.GaussianEliminationComplex in
theorem DerivedPatching.C.minimal_model_exists : DerivedPatching.C.MinimalComplexGaussianElimination := by
  intro A T _ _ s 𝔩 𝔪A C n dg hm hfin hle ⟨r, hr⟩ hfr ⟨u, hu⟩ hH
  have hr' : 𝔩 ^ r = ⊥ := le_bot_iff.1 (hr ▸ Ideal.pow_right_mono hle r)
  have hP : ∀ k j, Projective A ((toA (C k) s).X j) := fun k j => proj_of (C k) s (hfr k j)
  have hq := fun j => exists_basis_cohomology_mod_ideal (C true) s 𝔪A dg j (hH j).1 (hH j).2
  obtain ⟨ι, g0, hz⟩ := @vs (A ⧸ 𝔪A) (Ideal.Quotient.field 𝔪A) n (barC (toA (C true) s) 𝔪A) dg hq
  obtain ⟨g1, h1⟩ := lift_bar _ 𝔪A hr g0
  have hR := isCorrespondenceIsoModIdeal_of_iso (C true) s hu
  obtain ⟨g2, h2⟩ := tr hR hr' g1
  have hmin := min_of g1 𝔪A fun j i => by
    rw [← classModIdeal_eq_zero_iff, ← reduction_d_comm, h1]; exact hz j i
  have cD := operator_matrix_map_mk_eq_of_totalRelation hR h2 (L := g1.gs.D) (L' := g2.gs.D) fun y y' h => totalRelation_totalDifferential hR h
  have cT := fun f => operator_matrix_map_mk_eq_of_totalRelation hR h2 (L := Gd.pw (rho (C true) s f)) (L' := Gd.pw (rho (C false) s f))
    fun y y' h j => correspondenceOfIsoModIdeal_action_mem _ _ f (h j)
  let G : ∀ k, Gd (toA (C k) s) dg ι := fun k => match k with
    | true => g1
    | false => g2
  refine ⟨fun k => (G k).gs.Mx (G k).gs.D, fun k f => (G k).gs.Mx (Gd.pw (rho (C k) s f)),
    fun k => act_k _ _ _, ⟨cD, fun f => ⟨0, fun _ _ _ => rfl, ?_⟩⟩, ?_, fun k 𝔟 j => ann_k _ _ _ _ _⟩
  · rw [mul_zero, zero_mul, add_zero]
    ext i j
    have := congrFun (congrFun (cT f) i) j
    simpa [Matrix.map_apply, sub_eq_zero] using this
  · intro k i j
    cases k
    · have := congrFun (congrFun cD i) j
      have h3 := hle (Ideal.Quotient.eq.1 this)
      have h4 := 𝔪A.sub_mem (hmin i j) h3
      rw [sub_sub_cancel] at h4
      exact h4
    · exact hmin i j

end
