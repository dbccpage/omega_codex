import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.ProjectiveResolutions
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Transfer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.FrameProduct
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Pat.RankOne₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules Module

section
variable {A B : Type} [CommRing A] [CommRing B] {P Y : Cx A} {n : ℤ → ℕ}

theorem tens_basis (f : A →+* B) (b : ∀ k, Basis (Fin (n k)) A (P.X k)) : ∃ c : ∀ k, Basis (Fin (n k)) B (((OperatorCalculus.tens f).cx.obj P).X k),
    ∀ j k (g : P.X j →ₗ[A] P.X k), (coefficientEntry (OperatorCalculus.tens f) g).toMatrix (c j) (c k) = (g.toMatrix (b j) (b k)).map f :=
  letI := f.toAlgebra
  ⟨fun k => Algebra.TensorProduct.basis B (b k), fun j k g => LinearMap.toMatrix_baseChange B g (b j) (b k)⟩

theorem exists_coord {M : Type} [AddCommGroup M] [Module A M] {n} (b : Basis (Fin n) A M) (h : n = 1) :
    ∃ (v : M) (co : M →ₗ[A] A), ∀ y, co y • v = y := by
  subst h; exact ⟨b 0, b.coord 0, fun y => (Fin.sum_univ_one fun i => b.repr y i • b i).symm.trans (b.sum_repr y)⟩

theorem Dom.split (h : Dom P Y) (z : dif Y 0 (0 + 1) = 0) {v} {co : P.X 0 →ₗ[A] A} (e : ∀ y, co y • v = y) {𝔞 : Ideal A} (m : Y.X 0 →ₗ[A] A ⧸ 𝔞)
    (cl : ∀ y, m (dif Y (0 - 1) 0 y) = 0) {y₀} (one : m y₀ = 1) :
    ∃ (ι : P ⟶ Y) (π : Y ⟶ P), (∀ y, m (ι.f 0 y) = Ideal.Quotient.mk _ (co y)) ∧ ∀ y, Ideal.Quotient.mk _ (co (π.f 0 y)) = m y := by
  obtain ⟨C, _, π, ι, h⟩ := h
  choose w hw using fun c => Ideal.Quotient.mk_surjective (m ((ι c).f 0 v))
  have K (c y) : m ((ι c).f 0 y) = Ideal.Quotient.mk _ (w c * co y) := by
    conv_lhs => rw [← e y, map_smul, map_smul, ← hw]
    rw [mul_comm]; rfl
  have L (y) : m y = ∑ c, Ideal.Quotient.mk _ (w c * co ((π c).f 0 y)) := by
    obtain ⟨a, b, h⟩ := h 0
    rw [Submodule.bot_smul, Submodule.mem_bot, z, LinearMap.comp_zero, sub_zero, sub_eq_zero] at h
    have : m (y - (∑ c, π c ≫ ι c).f 0 y) = 0 := congr(m ($h y)).trans (cl _)
    rw [map_sub, sub_eq_zero, sum_at, map_sum] at this
    simp only [← K]; exact this
  refine ⟨∑ c, co ((π c).f 0 y₀) • ι c, ∑ c, w c • π c, fun y => ?_, fun y => by rw [sum_at]; simp [L]⟩
  rw [sum_at, ← one_mul (Ideal.Quotient.mk 𝔞 _), ← one, L y₀, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by simp [K, Algebra.smul_def]; ring
end

variable {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] {𝒰 : Ultrafilter I} (x : (∀ i, A i) →+* Λ)
  {P X Y : ∀ i, Cx (A i)} {𝔞 𝔞' : ∀ i, Ideal (A i)} {𝔟 𝔠 : Ideal Λ} {j k : ℤ} {n : ℤ → ℕ}

def pL (g : ∀ i, (X i).X j →ₗ[A i] (Y i).X k) : (pat x X).X j →ₗ[Λ] (pat x Y).X k := coefficientEntry (OperatorCalculus.tens x) (FrameProduct.pl g)

theorem pL_fun_sub (f g : ∀ i, (X i).X j →ₗ[A i] (Y i).X k) : pL x (fun i => f i - g i) = pL x f - pL x g := map_sub (coefficientEntry (OperatorCalculus.tens x)) (FrameProduct.pl f) (FrameProduct.pl g)
theorem pL_fun_comp {l} (f : ∀ i, (X i).X j →ₗ[A i] (Y i).X k) (g : ∀ i, (P i).X l →ₗ[A i] (X i).X j) : pL x (fun i => f i ∘ₗ g i) = pL x f ∘ₗ pL x g :=
  cent_map_comp (OperatorCalculus.tens x) (FrameProduct.pl f) (FrameProduct.pl g)

theorem exists_basis_toMatrix_pL (b : ∀ i k, Basis (Fin (n k)) (A i) ((P i).X k)) : ∃ c : ∀ k, Basis (Fin (n k)) Λ ((pat x P).X k),
    ∀ j k (g : ∀ i, (P i).X j →ₗ[A i] (P i).X k) s t, (pL x g).toMatrix (c j) (c k) s t = x fun i => (g i).toMatrix (b i j) (b i k) s t := by
  let e (k) : (OperatorCalculus.pi P).X k ≃ₗ[∀ i, A i] Fin (n k) → ∀ i, A i :=
    { toFun y s i := (b i k).equivFun (y i) s
      invFun a i := (b i k).equivFun.symm (a · i)
      left_inv y := funext fun i => (b i k).equivFun.symm_apply_apply _
      right_inv a := funext₂ fun s i => congrFun ((b i k).equivFun.apply_symm_apply (a · i)) s
      map_add' y z := funext₂ fun s i => congrFun ((b i k).equivFun.map_add (y i) (z i)) s
      map_smul' a y := funext₂ fun s i => congrFun ((b i k).equivFun.map_smul (a i) (y i)) s }
  obtain ⟨c, h⟩ := tens_basis x fun k => Basis.ofEquivFun (e k)
  refine ⟨c, fun j k g s t => (congrFun₂ (h j k (FrameProduct.pl g)) s t).trans (congrArg x (funext fun i => ?_))⟩
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.coe_ofEquivFun]
  have : (b i j).equivFun.symm (fun s => (Pi.single t 1 : Fin (n j) → ∀ i, A i) s i) = b i j t := by simp [Pi.single_apply, ite_apply]
  rw [← this]; rfl

variable {x}

theorem into_sup (h : Into x 𝔞 𝔟) (h' : Into x 𝔞' 𝔠) : Into x (fun i => 𝔞 i ⊔ 𝔞' i) (𝔟 ⊔ 𝔠) := fun a m => by
  choose u hu v hv e using fun i => Submodule.mem_sup.1 (m i)
  rw [← show u + v = a from funext e, map_add]; exact Submodule.add_mem_sup (h u hu) (h' v hv)

variable [IsLocalRing Λ] [IsNoetherianRing Λ] (h : IsLim 𝒰 x)
include h

theorem patchedMap_mem_null (le : Into x 𝔞 𝔟) {f : ∀ i, X i ⟶ Y i} (e : ∀ᶠ i in 𝒰, f i ∈ NullMapsInDegree _ _ (𝔞 i) k) : patchedMap x f ∈ NullMapsInDegree _ _ 𝔟 k := by
  have sm {g : ∀ i, (X i).X k →ₗ[A i] (Y i).X k} (e : ∀ᶠ i in 𝒰, g i ∈ 𝔞 i • (⊤ : Submodule (A i) _)) : pL x g ∈ 𝔟 • (⊤ : Submodule Λ _) := by
    obtain ⟨G, rfl⟩ : ∃ G : ∀ i, Mat (X i) (Y i), (G · k k) = g := ⟨fun i => Pi.single k (Pi.single k (g i)), by simp⟩
    exact h.small le e
  obtain ⟨a, e⟩ := Filter.skolem.1 e
  obtain ⟨b, e⟩ := Filter.skolem.1 e
  have := sm e
  rw [pL_fun_sub, pL_fun_sub, pL_fun_comp, pL_fun_comp] at this
  exact ⟨pL x a, pL x b, this⟩

variable (b : ∀ i k, Basis (Fin (n k)) (A i) ((P i).X k)) {ε : (pat x P).X 0 →ₗ[Λ] Λ ⧸ 𝔠} (res : IsRes _ ε)
include b res

theorem uniform (k) : ∃ 𝔫, Into x 𝔫 ⊥ ∧ ∀ᶠ i in 𝒰, ∀ φ : P i ⟶ P i, (∃ w, at' _ _ 0 φ = dif (P i) (-1) 0 ∘ₗ w) → φ ∈ NullMapsInDegree _ _ (𝔫 i) k := by
  classical
  obtain ⟨c, hc⟩ := exists_basis_toMatrix_pL x b
  have su {j k} (G : (pat x P).X j →ₗ[Λ] (pat x P).X k) : ∃ g, pL x g = G := by
    choose l hl using h.surj
    exact ⟨fun i => Matrix.toLin (b i j) (b i k) ((G.toMatrix (c j) (c k)).map (l · i)),
      (LinearMap.toMatrix (c j) (c k)).injective (by ext s t; simp [hc, hl])⟩
  obtain ⟨r, g, -, ker⟩ := h.ker
  obtain ⟨ν, hν⟩ := h.free
  let T (i) := {φ : P i ⟶ P i // ∃ w, at' _ _ 0 φ = dif (P i) (-1) 0 ∘ₗ w}
  have ne (i) : Nonempty (T i) := ⟨0, 0, by simp⟩
  let G (i) (m : ℕ) := ∀ φ : T i, φ.1 ∈ NullMapsInDegree _ _ (Ideal.span (Set.range (g · i)) ^ m) k
  have K (m) : ∀ᶠ i in 𝒰, G i m := los fun φ => by
    choose w hw using fun i => (φ i).2
    have e : ((patchedMap x fun i => (φ i).1).f 0).hom = dif (pat x P) (-1) 0 ∘ₗ pL x w := (congrArg (pL x) (funext hw)).trans (pL_fun_comp x _ w)
    obtain ⟨u, v, z⟩ := res.nl (f := patchedMap x fun i => (φ i).1) (fun y => congr(ε ($e y)).trans (res.zero.apply_apply_eq_zero _)) k
    obtain ⟨u, rfl⟩ := su u
    obtain ⟨v, rfl⟩ := su v
    rw [Submodule.bot_smul] at z
    suffices ∀ f : ∀ i, (P i).X k →ₗ[A i] (P i).X k, pL x f = 0 → ∀ᶠ i in 𝒰, f i ∈ Ideal.span (Set.range (g · i)) ^ m • (⊤ : Submodule (A i) _) from
      (this (fun i => at' _ _ k (φ i).1 - dif _ _ k ∘ₗ u i - v i ∘ₗ dif _ k _) (by rw [pL_fun_sub, pL_fun_sub, pL_fun_comp, pL_fun_comp]; exact z)).mono
        fun i e => ⟨u i, v i, e⟩
    intro f z
    filter_upwards [Filter.eventually_all.2 fun s : _ × _ => (ker _).1 ((hc k k f s.1 s.2).symm.trans (by simp [z])) m] with i e
    rw [← ((b i k).linearMap (b i k)).sum_repr (f i)]
    exact sum_mem fun s _ => Submodule.smul_mem_smul (e s) trivial
  refine ⟨fun i => Ideal.span (Set.range (g · i)) ^ Nat.findGreatest (G i) (ν i), fun a e => (ker a).2 fun m => ?_,
    (K 0).mono fun i e φ w => Nat.findGreatest_spec (P := G i) (Nat.zero_le _) e ⟨φ, w⟩⟩
  filter_upwards [K m, hν.eventually_ge_atTop m] with i u v using Ideal.pow_le_pow_right (Nat.le_findGreatest v u) (e i)

variable (n0 : n 0 = 1)
include n0

theorem rigid (hX : ∀ᶠ i in 𝒰, Dom (P i) (X i)) (hY : ∀ᶠ i in 𝒰, Dom (P i) (Y i)) (le : Into x 𝔞 𝔟) {f : ∀ i, X i ⟶ Y i}
    (z : ∀ᶠ i in 𝒰, ∀ y, (f i).f 0 y ∈ boundary₂ _ (𝔞 i) 0) : Null 𝔟 0 (mat (patchedMap x f)) := null_mat.2 fun k => by
  obtain ⟨𝔫, l, u⟩ := uniform h b res k
  refine mem_null_mono (patchedMap_mem_null h (into_sup le l) ?_) (by simp)
  filter_upwards [hX, hY, z, u] with i hX hY z u
  obtain ⟨v, co, e⟩ := exists_coord (b i 0) n0
  refine hX.nl hY fun ι π => ?_
  have : (ι ≫ f i ≫ π).f 0 v ∈ boundary₂ _ (𝔞 i) 0 := hom_apply_mem_boundaries₃ π (z _)
  generalize ι ≫ f i ≫ π = φ at *
  obtain ⟨w, m⟩ := (mem_boundaries_iff_sub_mem_smul_top (show (-1 : ℤ) + 1 = 0 from rfl)).1 this
  obtain ⟨a, m, q⟩ : ∃ a ∈ 𝔞 i, a • v = φ.f 0 v - dif (P i) (-1) 0 w := ⟨_, by simpa using small_map co m, e _⟩
  rw [← sub_add_cancel φ (a • 𝟙 _)]
  refine add_mem (mem_null_mono (u _ ⟨co.smulRight w, LinearMap.ext fun y => ?_⟩) le_sup_right) (smul_mem_null (Ideal.mem_sup_left m) _)
  conv_lhs => rw [← e y, map_smul]
  simp [at', q]

theorem exists_piece (hY : ∀ᶠ i in 𝒰, Dom (P i) (Y i)) (top : ∀ i, dif (Y i) 0 (0 + 1) = 0) (le : Into x 𝔞 𝔠) (m : ∀ i, (Y i).X 0 →ₗ[A i] A i ⧸ 𝔞 i)
    (cl : ∀ i y, m i (dif (Y i) (0 - 1) 0 y) = 0) (one : ∀ i, ∃ y, m i y = 1) :
    ∃ (ι : pat x P ⟶ pat x Y) (π : pat x Y ⟶ pat x P), Null ⊥ 0 (mat (ι ≫ π - 𝟙 _)) ∧
      (∀ (z : ∀ i, Y i ⟶ Y i) (a : ∀ i, A i), (∀ᶠ i in 𝒰, ∀ y, m i ((z i).f 0 y) = a i • m i y) → Null 𝔠 0 (mat (patchedMap x z ≫ π - x a • π))) ∧
      ∀ (z : ∀ i, Y i ⟶ Y i) 𝔞' 𝔟, Into x 𝔞' 𝔟 → (∀ᶠ i in 𝒰, ∀ y, m i y = 0 → (z i).f 0 y ∈ boundary₂ _ (𝔞' i) 0) →
        Null 𝔟 0 (mat (patchedMap x z - π ≫ ι ≫ patchedMap x z)) := by
  choose v co e using fun i => exists_coord (b i 0) n0
  obtain ⟨ι, H⟩ := Filter.skolem.1 (hY.mono fun i d => d.split (top i) (e i) (m i) (cl i) (one i).choose_spec)
  obtain ⟨π, H⟩ := Filter.skolem.1 H
  refine ⟨patchedMap x ι, patchedMap x π, ?_, fun z a q => ?_, fun z 𝔞' 𝔟 le q => ?_⟩
  · obtain ⟨a, q⟩ : ∃ a : ∀ i, 𝔞 i, ∀ᶠ i in 𝒰, mat (ι i ≫ π i - 𝟙 _) 0 0 = mat ((a i).1 • 𝟙 (P i)) 0 0 := by
      refine (Filter.skolem (P := fun i (a : 𝔞 i) => mat (ι i ≫ π i - 𝟙 _) 0 0 = mat (a.1 • 𝟙 (P i)) 0 0)).1 (H.mono fun i H =>
        ⟨⟨co i ((ι i ≫ π i - 𝟙 (P i)).f 0 (v i)), Ideal.Quotient.eq_zero_iff_mem.1 (by simp [H.1, H.2])⟩, LinearMap.ext fun y => ?_⟩)
      rw [← e i y, map_smul, map_smul, mat_same, mat_same]
      exact congrArg _ (e i _).symm
    have := h.entry_congr (f := fun i => mat (ι i ≫ π i - 𝟙 _)) (g := fun i => mat ((a i).1 • 𝟙 (P i))) q
    rw [patchedGradedMap_mat, patchedGradedMap_mat, mat_same, mat_same, patchedMap_sub, patchedMap_comp₂, patchedMap_smul, patchedMap_id] at this
    refine null_mat.2 (res.nl fun y => congr(ε ($this y)).trans ?_)
    simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 (le _ fun i => (a i).2)]
  · rw [← patchedMap_comp₂, ← patchedMap_smul, ← patchedMap_sub]
    refine rigid h b res n0 hY (.of_forall fun i => ⟨Unit, inferInstance, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩) le ?_
    filter_upwards [H, q] with i H q y
    rw [← e i ((z i ≫ π i - a i • π i).f 0 y)]
    exact smul_mem_boundaries (Ideal.Quotient.eq_zero_iff_mem.1 (by simp [H.2, q, Algebra.smul_def])) _
  rw [← patchedMap_comp₂, ← patchedMap_comp₂, ← patchedMap_sub]
  refine rigid h b res n0 hY hY le ?_
  filter_upwards [H, q] with i H q y
  simpa using q (y - (ι i).f 0 ((π i).f 0 y)) (by simp [H.1, H.2])

end ArtinAllFields.Pat.RankOne₂
