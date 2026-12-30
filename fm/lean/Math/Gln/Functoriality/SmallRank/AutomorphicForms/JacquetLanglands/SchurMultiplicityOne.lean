import Mathlib
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.IndependentRestatement
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.ParallelWeightTwo
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section
open Representation
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
section schur
variable {G X V : Type} [Group G] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
def fixedVectorsSubmodule (ρ : Representation ℂ G X) (K : Subgroup G) : Submodule ℂ X where
  carrier := {x | ∀ k ∈ K, ρ k x = x}
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ ha k hk := by simp [ha k hk]
theorem exists_eq_smul_of_intertwining (ρ : Representation ℂ G X) (π : Representation ℂ G V) (hπ : π.IsIrreducible)
    (S T : IntertwiningMap π ρ) (hS : S ≠ 0)
    (hc : ∀ W : Submodule ℂ X, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → ∃ W' : Submodule ℂ X, (∀ g, ∀ x ∈ W', ρ g x ∈ W') ∧ IsCompl W W')
    (hA : ∀ A : X →ₗ[ℂ] X, (∀ g x, A (ρ g x) = ρ g (A x)) → ∀ W : Submodule ℂ X, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → ∀ x ∈ W, A x ∈ W)
    (hK : ∀ x, ∃ K : Subgroup G, (∀ k ∈ K, ρ k x = x) ∧ FiniteDimensional ℂ (fixedVectorsSubmodule ρ K)) :
    ∃ c : ℂ, ∀ v, T v = c • S v := by
  have inj : Function.Injective S := (IsIrreducible.injective_or_eq_zero S).resolve_right hS
  have eS (g v) : S (π g v) = ρ g (S v) := LinearMap.congr_fun (S.isIntertwining' g) v
  have eT (g v) : T (π g v) = ρ g (T v) := LinearMap.congr_fun (T.isIntertwining' g) v
  set L : V →ₗ[ℂ] X := S.toLinearMap with hL
  have hLi : Function.Injective L := inj
  set W := LinearMap.range L with hW
  have iW : ∀ g, ∀ x ∈ W, ρ g x ∈ W := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨π g v, eS g v⟩
  obtain ⟨W', iW', cW⟩ := hc W iW
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofInjective L hLi
  have ee (v) : (e v : X) = S v := rfl
  let P : X →ₗ[ℂ] W := W.linearProjOfIsCompl W' cW
  have Pw (w : W) : P w = w := Submodule.linearProjOfIsCompl_apply_left cW w
  have Pz (w : W') : P w = 0 := Submodule.linearProjOfIsCompl_apply_right cW w
  have Pe (g x) : (P (ρ g x) : X) = ρ g (P x) := by
    obtain ⟨a, b, rfl⟩ : ∃ (a : W) (b : W'), x = a + b := by
      have := Submodule.mem_sup.1 (cW.sup_eq_top ▸ Submodule.mem_top (x := x))
      obtain ⟨a, ha, b, hb, h⟩ := this
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩
    have h1 : P (ρ g a) = ⟨ρ g a, iW g _ a.2⟩ := Pw ⟨_, _⟩
    have h2 : P (ρ g b) = 0 := Pz ⟨_, iW' g _ b.2⟩
    simp [map_add, h1, h2, Pw, Pz]
  let A : X →ₗ[ℂ] X := T.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ P
  have Ae (g x) : A (ρ g x) = ρ g (A x) := by
    have h0 : e.symm (P (ρ g x)) = π g (e.symm (P x)) := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [Pe, ee, eS, ← ee, LinearEquiv.apply_symm_apply]
    show T (e.symm (P (ρ g x))) = ρ g (T (e.symm (P x)))
    rw [h0, eT]
  have AS (v) : A (S v) = T v := by
    show T (e.symm (P (S v))) = T v
    congr 1
    rw [LinearEquiv.symm_apply_eq]
    exact Pw (e v)
  have TW (v) : T v ∈ W := AS v ▸ hA A Ae W iW _ ⟨v, rfl⟩
  let B : V →ₗ[ℂ] V := e.symm.toLinearMap ∘ₗ (LinearMap.codRestrict W T.toLinearMap TW)
  have SB (v) : S (B v) = T v := by
    have : (e (B v) : X) = T v := by
      show (e (e.symm _) : X) = _
      rw [LinearEquiv.apply_symm_apply]; rfl
    exact this
  have Be (g v) : B (π g v) = π g (B v) := inj (by rw [SB, eT, eS, SB])
  obtain ⟨v₀, hv₀⟩ : ∃ v, S v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS (IntertwiningMap.ext (LinearMap.ext h))
  obtain ⟨K, hK1, hK2⟩ := hK (S v₀)
  let VK : Submodule ℂ V := fixedVectorsSubmodule π K
  let m : VK →ₗ[ℂ] fixedVectorsSubmodule ρ K := LinearMap.codRestrict _ (L ∘ₗ VK.subtype) fun v k hk => by
    show ρ k (S v.1) = S v.1
    rw [← eS, v.2 k hk]
  have fd : FiniteDimensional ℂ VK := FiniteDimensional.of_injective m fun a b h =>
    Subtype.ext (inj (congrArg Subtype.val h))
  have mv : v₀ ∈ VK := fun k hk => inj (by rw [eS, hK1 k hk])
  have nt : Nontrivial VK := ⟨⟨⟨v₀, mv⟩, 0, fun h => hv₀ (by
    rw [show v₀ = 0 from congrArg Subtype.val h]; exact map_zero _)⟩⟩
  let BK : Module.End ℂ VK := LinearMap.restrict B fun v hv k hk => by
    show π k (B v) = B v
    rw [← Be, hv k hk]
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue BK
  obtain ⟨u, hu⟩ := hc'.exists_hasEigenvector
  have hu1 : B u.1 = c • u.1 := congrArg Subtype.val hu.apply_eq_smul
  have hu0 : u.1 ≠ 0 := fun h => hu.2 (Subtype.ext h)
  let N : Subrepresentation π := ⟨LinearMap.ker (B - c • (LinearMap.id : V →ₗ[ℂ] V)), fun g v hv => by
    have : B v = c • v := by simpa [sub_eq_zero] using hv
    simp [Be, this]⟩
  have top : N = ⊤ := (hπ.eq_bot_or_eq_top N).resolve_left fun h => hu0 (by
    have : u.1 ∈ N := by
      show u.1 ∈ LinearMap.ker _
      simp [hu1]
    rw [h] at this
    exact this)
  refine ⟨c, fun v => ?_⟩
  have hv : v ∈ N := top ▸ (by trivial : v ∈ (⊤ : Subrepresentation π))
  have : B v = c • v := by
    have : (B - c • (LinearMap.id : V →ₗ[ℂ] V)) v = 0 := hv
    simpa [sub_eq_zero] using this
  rw [← SB, this, map_smul]
end schur
section fourier
variable {Z X : Type} [CommGroup Z] [AddCommGroup X] [Module ℂ X]
theorem fourier (act : Z →* Module.End ℂ X) (H : Subgroup Z) [Finite (Z ⧸ H)] (x : X) (hH : ∀ h ∈ H, act h x = x)
    (W : Submodule ℂ X) (hx : x ∈ W) (hW : ∀ z, ∀ y ∈ W, act z y ∈ W) :
    ∃ (I : Type) (_ : Fintype I) (y : I → X), x = ∑ i, y i ∧ ∀ i, y i ∈ W ∧ ∀ z, ∃ c : ℂ, act z (y i) = c • y i := by
  classical
  let A := Additive (Z ⧸ H)
  have : Fintype A := Fintype.ofFinite A
  let q : Z → A := fun z => Additive.ofMul (z : Z ⧸ H)
  have qm (a b) : q (a * b) = q a + q b := rfl
  let o : A → Z := fun a => Quotient.out (Additive.toMul a)
  have qo (a) : q (o a) = a := by
    show Additive.ofMul (((Quotient.out (Additive.toMul a)) : Z) : Z ⧸ H) = a
    rw [QuotientGroup.out_eq']; rfl
  have eq (a b) (h : q a = q b) : act a x = act b x := by
    have h2 : a⁻¹ * b ∈ H := QuotientGroup.eq.1 (Additive.ofMul.injective h)
    calc act a x = act a (act (a⁻¹ * b) x) := by rw [hH _ h2]
      _ = act (a * (a⁻¹ * b)) x := by rw [map_mul act a]; rfl
      _ = act b x := by simp
  let t : A → X := fun a => act (o a) x
  have tz (z a) : act z (t a) = t (q z + a) := by
    show (act z) (act (o a) x) = _
    rw [← Module.End.mul_apply, ← map_mul]
    exact eq _ _ (by rw [qm, qo, qo])
  have c0 : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let y : AddChar A ℂ → X := fun ψ => (Fintype.card A : ℂ)⁻¹ • ∑ a, ψ (-a) • t a
  refine ⟨AddChar A ℂ, inferInstance, y, ?_, fun ψ => ⟨?_, fun z => ⟨ψ (q z), ?_⟩⟩⟩
  · have : ∑ ψ, y ψ = (Fintype.card A : ℂ)⁻¹ • ∑ a, (∑ ψ : AddChar A ℂ, ψ (-a)) • t a := by
      simp only [y, ← Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
    rw [this]
    simp only [AddChar.sum_apply_eq_ite, neg_eq_zero, ite_smul, zero_smul]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp), if_pos rfl, smul_smul, inv_mul_cancel₀ c0, one_smul]
    show x = act (o 0) x
    exact (eq _ 1 (by rw [qo])).symm ▸ (by simp)
  · exact W.smul_mem _ (W.sum_mem fun a _ => W.smul_mem _ (hW _ _ hx))
  · show act z ((Fintype.card A : ℂ)⁻¹ • ∑ a, ψ (-a) • t a) = ψ (q z) • ((Fintype.card A : ℂ)⁻¹ • ∑ a, ψ (-a) • t a)
    rw [map_smul, map_sum, smul_comm, Finset.smul_sum (r := ψ (q z))]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft (q z)) _ _ fun a => ?_
    simp only [map_smul, tz, Equiv.coe_addLeft, smul_smul]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
end fourier
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex GT TensorProduct NumberField.InfinitePlace.Completion
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
open QuaternionJacquetLanglands.IndependentRestatement
variable {F : Type} [Field F] [NumberField F]
theorem finiteAdelicInclusion_eq : (IndependentRestatement.finiteAdelicToAdelicGL2 : GL (Fin 2) (FiniteAdeles₅ F) →* G F) = M.finiteAdelicInclusionGL2 F := rfl
def FiniteAdelicStabiliser (φ : G F → ℂ) : Subgroup (GL (Fin 2) (FiniteAdeles₅ F)) where
  carrier := {k | ∀ g, φ (g * IndependentRestatement.finiteAdelicToAdelicGL2 k) = φ g}
  mul_mem' {a b} ha hb g := by rw [map_mul, ← mul_assoc, hb, ha]
  one_mem' g := by simp
  inv_mem' {a} ha g := by
    have := ha (g * IndependentRestatement.finiteAdelicToAdelicGL2 a⁻¹)
    rw [mul_assoc, ← map_mul] at this
    simpa using this.symm
theorem emb_comm {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (i₁ : A →ₙ+* C) (i₂ : B →ₙ+* C)
    (h : ∀ a b, i₁ a * i₂ b = 0) (x : GL (Fin 2) A) (y : GL (Fin 2) B) :
    emb i₁ x * emb i₂ y = emb i₂ y * emb i₁ x := by
  apply Units.ext
  show (1 + (x.val - 1).map i₁) * (1 + (y.val - 1).map i₂) = (1 + (y.val - 1).map i₂) * (1 + (x.val - 1).map i₁)
  generalize hP : x.val - 1 = P
  generalize hQ : y.val - 1 = Q
  have h1 : P.map i₁ * Q.map i₂ = 0 := by
    ext i j; simp [Matrix.mul_apply, h]
  have h2 : Q.map i₂ * P.map i₁ = 0 := by
    ext i j; simp [Matrix.mul_apply, mul_comm (i₂ _), h]
  simp only [mul_add, add_mul, one_mul, mul_one, h1, h2]
  abel
theorem comm {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : GL (Fin 2) 𝕜)
    (h : GL (Fin 2) (FiniteAdeles₅ F)) : jInf w e x * IndependentRestatement.finiteAdelicToAdelicGL2 h = IndependentRestatement.finiteAdelicToAdelicGL2 h * jInf w e x :=
  emb_comm _ _ (fun _ _ => Prod.ext (mul_zero _) (zero_mul _)) x h
theorem diff {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 2) 𝕜 →* H) {φ : H → ℂ} (hs : SmoothAt j φ)
    (X : Matrix (Fin 2) (Fin 2) 𝕜) (g : H) : DifferentiableAt ℝ (fun t : ℝ => φ (g * j (ex X t))) 0 := by
  obtain ⟨Φ, h1, h2⟩ := hs g
  let Y : Bd.MM 𝕜 := X
  have e (t : ℝ) : (ex X t).val = Bd.ex (t • Y) := by
    have := congrArg Units.val (Bd.matrixExpUnit_smul t Y)
    rw [Bd.ex_val] at this
    exact this.symm
  have e0 : Bd.ex (0 : Bd.MM 𝕜) = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    have := congrArg Units.val (Bd.matrixExpUnit_zero (𝕜 := 𝕜))
    rw [Bd.ex_val] at this
    exact this
  have f : (fun t : ℝ => φ (g * j (ex X t))) = Φ ∘ fun t : ℝ => Bd.ex (t • Y) := funext fun t => by
    rw [h2, e]; rfl
  rw [f]
  have hS : IsOpen {x : Fin 2 → Fin 2 → 𝕜 | (Matrix.of x).det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const
  have m : (Bd.ex ((0 : ℝ) • Y)) ∈ {x : Fin 2 → Fin 2 → 𝕜 | (Matrix.of x).det ≠ 0} := by
    rw [zero_smul, e0]
    show (1 : Matrix (Fin 2) (Fin 2) 𝕜).det ≠ 0
    simp
  have d1 : DifferentiableAt ℝ Φ (Bd.ex ((0 : ℝ) • Y)) :=
    ((h1.contDiffAt (hS.mem_nhds m)).differentiableAt (by simp))
  have d2 : DifferentiableAt ℝ (fun t : ℝ => Bd.ex (t • Y)) 0 := by
    have a : DifferentiableAt ℝ (Bd.ex (𝕜 := 𝕜)) ((0 : ℝ) • Y) := by
      rw [zero_smul]; exact Bd.ex_strict.hasFDerivAt.differentiableAt
    have b : DifferentiableAt ℝ (fun t : ℝ => t • Y) 0 := by fun_prop
    exact DifferentiableAt.comp (g := Bd.ex) (f := fun t : ℝ => t • Y) (0 : ℝ) a b
  exact DifferentiableAt.comp (0 : ℝ) d1 d2
section lie
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 2) 𝕜 →* H) {φ ψ : H → ℂ}
theorem lie_add (a : SmoothAt j φ) (b : SmoothAt j ψ) (X : Matrix (Fin 2) (Fin 2) 𝕜) (g : H) :
    lie j X (φ + ψ) g = lie j X φ g + lie j X ψ g :=
  deriv_fun_add (diff j a X g) (diff j b X g)
theorem lie_smul (a : SmoothAt j φ) (c : ℂ) (X : Matrix (Fin 2) (Fin 2) 𝕜) (g : H) :
    lie j X (c • φ) g = c * lie j X φ g :=
  deriv_const_mul c (diff j a X g)
theorem smoothAt_add (a : SmoothAt j φ) (b : SmoothAt j ψ) : SmoothAt j (φ + ψ) := fun g => by
  obtain ⟨Φ, h1, h2⟩ := a g
  obtain ⟨Ψ, k1, k2⟩ := b g
  exact ⟨Φ + Ψ, h1.add k1, fun h => by simp only [Pi.add_apply, h2, k2]; rfl⟩
theorem smoothAt_smul (a : SmoothAt j φ) (c : ℂ) : SmoothAt j (c • φ) := fun g => by
  obtain ⟨Φ, h1, h2⟩ := a g
  exact ⟨c • Φ, contDiffOn_const.smul h1, fun h => by simp only [Pi.smul_apply, h2]; rfl⟩
end lie
theorem ci {φ : G F → ℂ} (hc : Continuous φ) (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (μ : Measure (Ad F)) [μ.IsAddHaarMeasure]
    (D : Set (Ad F)) (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ) (g : G F) :
    IntegrableOn (fun x => φ (n x * g)) D μ := by
  have hfin : μ D < ⊤ := ((sanDom F).2 μ μ D D hD hD).2.1
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hfin⟩
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound (hc.comp (AdeleQuotientUnipotent.n_cont.mul continuous_const)).aestronglyMeasurable C
    (.of_forall fun x => hC _)
theorem isOpen_finiteAdelicStabiliser {φ : G F → ℂ} (h : IsCuspWt2 φ) : IsOpen (FiniteAdelicStabiliser φ : Set (GL (Fin 2) (FiniteAdeles₅ F))) := h.level
variable (F) in
def Sub : Submodule ℂ (G F → ℂ) where
  carrier := {φ | IsCuspWt2 φ}
  add_mem' {a b} ha hb :=
    { cont := ha.cont.add hb.cont
      inv := fun γ g => by simp [ha.inv, hb.inv]
      level := Subgroup.isOpen_mono (H₁ := FiniteAdelicStabiliser a ⊓ FiniteAdelicStabiliser b) (H₂ := FiniteAdelicStabiliser (a + b)) (fun k hk g => by
        simp [show a _ = a _ from hk.1 g, show b _ = b _ from hk.2 g]) ((isOpen_finiteAdelicStabiliser ha).inter (isOpen_finiteAdelicStabiliser hb))
      smooth := fun w hw => smoothAt_add _ (ha.smooth w hw) (hb.smooth w hw)
      wt := fun w hw θ g => by simp [ha.wt, hb.wt, mul_add]
      hol := fun w hw g => by
        rw [lie_add _ (ha.smooth w hw) (hb.smooth w hw), lie_add _ (ha.smooth w hw) (hb.smooth w hw)]
        linear_combination ha.hol w hw g + hb.hol w hw g
      cen := fun w hw c g => by simp [ha.cen, hb.cen]
      bdd := by
        obtain ⟨A, hA⟩ := ha.bdd
        obtain ⟨B, hB⟩ := hb.bdd
        exact ⟨A + B, fun g => (norm_add_le _ _).trans (add_le_add (hA g) (hB g))⟩
      cusp := fun μ _ D hD g => by
        simp only [Pi.add_apply]
        rw [integral_add (ci ha.cont ha.bdd μ D hD g) (ci hb.cont hb.bdd μ D hD g), ha.cusp μ D hD g, hb.cusp μ D hD g,
          add_zero] }
  zero_mem' :=
    { cont := continuous_const
      inv := fun _ _ => rfl
      level := by
        have : {k : GL (Fin 2) (FiniteAdeles₅ F) | ∀ g, (0 : G F → ℂ) (g * IndependentRestatement.finiteAdelicToAdelicGL2 k) = (0 : G F → ℂ) g} = Set.univ :=
          Set.eq_univ_of_forall fun _ _ => rfl
        exact this ▸ isOpen_univ
      smooth := fun w hw g => ⟨0, contDiffOn_const, fun _ => rfl⟩
      wt := fun w hw θ g => by simp
      hol := fun w hw g => by simp [lie]
      cen := fun _ _ _ _ => rfl
      bdd := ⟨0, by simp⟩
      cusp := fun μ _ D hD g => by simp }
  smul_mem' c {a} ha :=
    { cont := continuous_const.mul ha.cont
      inv := fun γ g => by simp [ha.inv]
      level := Subgroup.isOpen_mono (H₁ := FiniteAdelicStabiliser a) (H₂ := FiniteAdelicStabiliser (c • a)) (fun k hk g => by
        simp [show a _ = a _ from hk g]) (isOpen_finiteAdelicStabiliser ha)
      smooth := fun w hw => smoothAt_smul _ (ha.smooth w hw) c
      wt := fun w hw θ g => by simp [ha.wt]; ring
      hol := fun w hw g => by
        rw [lie_smul _ (ha.smooth w hw), lie_smul _ (ha.smooth w hw)]
        linear_combination c * ha.hol w hw g
      cen := fun w hw c' g => by simp [ha.cen]
      bdd := by
        obtain ⟨A, hA⟩ := ha.bdd
        exact ⟨‖c‖ * A, fun g => by
          simpa using mul_le_mul_of_nonneg_left (hA g) (norm_nonneg c)⟩
      cusp := fun μ _ D hD g => by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [integral_const_mul, ha.cusp μ D hD g, mul_zero] }
theorem S2_eq : IndependentRestatement.S2 F = Sub F := Submodule.span_eq (Sub F)
def tr (h : GL (Fin 2) (FiniteAdeles₅ F)) (φ : G F → ℂ) : G F → ℂ := fun x => φ (x * IndependentRestatement.finiteAdelicToAdelicGL2 h)
theorem tr_form {φ : G F → ℂ} (ha : IsCuspWt2 φ) (h : GL (Fin 2) (FiniteAdeles₅ F)) : IsCuspWt2 (tr h φ) where
  cont := ha.cont.comp (continuous_mul_const _)
  inv γ g := by simp [tr, mul_assoc, ha.inv]
  level := Subgroup.isOpen_mono (H₁ := (FiniteAdelicStabiliser φ).comap (MulAut.conj h⁻¹).toMonoidHom) (H₂ := FiniteAdelicStabiliser (tr h φ)) (fun k hk g => by
      have h1 : φ (g * IndependentRestatement.finiteAdelicToAdelicGL2 h * IndependentRestatement.finiteAdelicToAdelicGL2 (h⁻¹ * k * h)) = φ (g * IndependentRestatement.finiteAdelicToAdelicGL2 h) := by
        simpa using hk (g * IndependentRestatement.finiteAdelicToAdelicGL2 h)
      have h2 : g * IndependentRestatement.finiteAdelicToAdelicGL2 h * IndependentRestatement.finiteAdelicToAdelicGL2 (h⁻¹ * k * h) = g * IndependentRestatement.finiteAdelicToAdelicGL2 k * IndependentRestatement.finiteAdelicToAdelicGL2 h := by
        simp [map_mul, mul_assoc]
      rw [h2] at h1
      exact h1)
    ((isOpen_finiteAdelicStabiliser ha).preimage (by
      show Continuous fun k : GL (Fin 2) (FiniteAdeles₅ F) => h⁻¹ * k * h⁻¹⁻¹
      fun_prop))
  smooth w hw g := by
    obtain ⟨Φ, h1, h2⟩ := ha.smooth w hw (g * IndependentRestatement.finiteAdelicToAdelicGL2 h)
    refine ⟨Φ, h1, fun x => ?_⟩
    rw [← h2]
    simp only [tr, mul_assoc, comm]
  wt w hw θ g := by
    show φ (g * jInf w _ _ * IndependentRestatement.finiteAdelicToAdelicGL2 h) = _ * φ (g * IndependentRestatement.finiteAdelicToAdelicGL2 h)
    rw [mul_assoc, comm, ← mul_assoc, ha.wt]
  hol w hw g := by
    have := ha.hol w hw (g * IndependentRestatement.finiteAdelicToAdelicGL2 h)
    simpa only [lie, tr, mul_assoc, comm] using this
  cen w hw c g := by
    simp only [tr, mul_assoc, comm]
    rw [← mul_assoc, ha.cen]
  bdd := by
    obtain ⟨A, hA⟩ := ha.bdd
    exact ⟨A, fun g => hA _⟩
  cusp μ _ D hD g := by
    simp only [tr, mul_assoc]
    simpa [mul_assoc] using ha.cusp μ D hD (g * IndependentRestatement.finiteAdelicToAdelicGL2 h)
theorem of_gen {φ : G F → ℂ} (h1 : IsCusp φ) (h2 : M.Smooth (M.finiteAdelicInclusionGL2 F) φ) (h3 : ∀ w hw, M.IsHolomorphicWeightTwoAt φ w hw) : IsCuspWt2 φ where
  cont := h1.cont
  inv := h1.inv
  level := h2
  smooth w hw := (h3 w hw).1
  wt w hw := (h3 w hw).2.1
  hol w hw g := sub_eq_zero.2 ((h3 w hw).2.2.1 g)
  cen w hw := (h3 w hw).2.2.2
  bdd := h1.bdd
  cusp := h1.cusp
theorem to_gen {φ : G F → ℂ} (h : IsCuspWt2 φ) (h0 : φ ≠ 0) (hc : ∀ z : (Ad F)ˣ, ∃ c : ℂ, ∀ g, φ (diag z z * g) = c * φ g) :
    IsCusp φ ∧ M.Smooth (M.finiteAdelicInclusionGL2 F) φ ∧ ∀ w hw, M.IsHolomorphicWeightTwoAt φ w hw :=
  ⟨⟨h.cont, h.inv, hc, h.bdd, h.cusp, h0⟩, h.level, fun w hw =>
    ⟨h.smooth w hw, h.wt w hw, fun g => sub_eq_zero.1 (h.hol w hw g), h.cen w hw⟩⟩
theorem M_le : M.S2 F ≤ IndependentRestatement.S2 F := by
  rw [S2_eq]
  exact Submodule.span_le.2 fun φ h => of_gen h.1 h.2.1 h.2.2
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex GT TensorProduct NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
open QuaternionJacquetLanglands.IndependentRestatement
open GeneralLinearGroup (scalar)
variable {F : Type} [Field F] [NumberField F]
theorem emb_ap {A B : Type} [CommRing A] [CommRing B] (i : A →ₙ+* B) (x : GL (Fin 2) A) (a b : Fin 2) :
    (emb i x).val a b = (1 : Matrix (Fin 2) (Fin 2) B) a b + i (x.val a b - (1 : Matrix (Fin 2) (Fin 2) A) a b) := rfl
def uf (t : (IndependentRestatement.FiniteAdeles₅ F)ˣ) : (Ad F)ˣ := ⟨(1, t.val), (1, t⁻¹.val), Prod.ext (mul_one _) t.mul_inv, Prod.ext (mul_one _) t.inv_mul⟩
def uw (w : InfinitePlace F) (a : (w.Completion)ˣ) : (Ad F)ˣ :=
  ⟨((Pi.mulSingle w a.val : ∀ w : InfinitePlace F, w.Completion), 1), ((Pi.mulSingle w a⁻¹.val : ∀ w : InfinitePlace F, w.Completion), 1),
    Prod.ext (by
      show (Pi.mulSingle w a.val : ∀ w : InfinitePlace F, w.Completion) * Pi.mulSingle w a⁻¹.val = 1
      rw [← Pi.mulSingle_mul, a.mul_inv, Pi.mulSingle_one]) (mul_one _),
    Prod.ext (by
      show (Pi.mulSingle w a⁻¹.val : ∀ w : InfinitePlace F, w.Completion) * Pi.mulSingle w a.val = 1
      rw [← Pi.mulSingle_mul, a.inv_mul, Pi.mulSingle_one]) (mul_one _)⟩
theorem jf_scalar_eq_scalar_uf (t : (IndependentRestatement.FiniteAdeles₅ F)ˣ) : IndependentRestatement.finiteAdelicToAdelicGL2 (scalar _ t) = scalar _ (uf t) := by
  apply Units.ext
  ext a b : 2
  show (emb _ _).val a b = _
  rw [emb_ap]
  by_cases h : a = b
  · subst h
    simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact Prod.ext (add_zero _) (add_sub_cancel _ _)
  · simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
      sub_zero, zero_add, map_zero]
theorem diag_eq {A : Type} [CommRing A] (c : Aˣ) : diag c c = scalar _ c := by
  apply Units.ext
  ext a b
  fin_cases a <;> fin_cases b <;> simp [GT.diag]
theorem infinitePlaceInclusion_diag_eq_scalar (w : InfinitePlace F) (e : w.Completion ≃+* ℝ) (c : ℝˣ) :
    jInf w e (diag c c) = scalar _ (uw w (Units.map e.symm.toMulEquiv.toMonoidHom c)) := by
  rw [diag_eq]
  apply Units.ext
  ext a b : 2
  show (emb _ _).val a b = _
  rw [emb_ap]
  by_cases h : a = b
  · subst h
    simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    refine Prod.ext (funext fun w' => ?_) (add_zero _)
    show 1 + (Pi.single w (e.symm (c.val - 1)) : ∀ w : InfinitePlace F, w.Completion) w' =
      (Pi.mulSingle w (e.symm c.val) : ∀ w : InfinitePlace F, w.Completion) w'
    rcases eq_or_ne w' w with rfl | hne
    · simp [map_sub]
    · simp [hne]
  · simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
      sub_zero, zero_add, map_zero]
def RightStabiliser₃ (φ : G F → ℂ) : Subgroup (G F) where
  carrier := {k | ∀ g, φ (g * k) = φ g}
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  one_mem' g := by simp
  inv_mem' {a} ha g := by
    have := ha (g * a⁻¹)
    simpa using this.symm
def CentralScalarSubgroup (φ : G F → ℂ) : Subgroup (Ad F)ˣ := (RightStabiliser₃ φ).comap (scalar _)
def evalInfinitePlace (w : InfinitePlace F) : Ad F →* w.Completion where
  toFun x := x.1 w
  map_one' := rfl
  map_mul' _ _ := rfl
def finitePartHom₂ : Ad F →* IndependentRestatement.FiniteAdeles₅ F where
  toFun x := x.2
  map_one' := rfl
  map_mul' _ _ := rfl
theorem inf_inv [IsTotallyReal F] {φ : G F → ℂ} (h : IsCuspWt2 φ) (z : (Ad F)ˣ) (hz : z.val.2 = 1) : z ∈ CentralScalarSubgroup φ := by
  have e : z = ∏ w, uw w (Units.map (evalInfinitePlace w) z) := by
    apply Units.ext
    rw [Units.coe_prod]
    refine Prod.ext (funext fun w' => ?_) ?_
    · show evalInfinitePlace w' z.val = evalInfinitePlace w' _
      rw [map_prod, Finset.prod_eq_single w' (fun b _ hb => ?_) (by simp)]
      · show _ = (Pi.mulSingle w' (evalInfinitePlace w' z.val) : ∀ w : InfinitePlace F, w.Completion) w'
        simp
      · show (Pi.mulSingle b _ : ∀ w : InfinitePlace F, w.Completion) w' = 1
        simp [hb.symm]
    · show z.val.2 = finitePartHom₂ _
      rw [map_prod, hz]
      exact (Finset.prod_eq_one fun _ _ => rfl).symm
  rw [e]
  refine Subgroup.prod_mem _ fun w _ => ?_
  have hw : w.IsReal := IsTotallyReal.isReal w
  let r := ringEquivRealOfIsReal hw
  have e2 : uw w (Units.map (evalInfinitePlace w) z) = uw w (Units.map r.symm.toMulEquiv.toMonoidHom (Units.map r.toMulEquiv.toMonoidHom (Units.map (evalInfinitePlace w) z))) := by
    congr 1
    apply Units.ext
    simp
  rw [e2]
  show GeneralLinearGroup.scalar _ _ ∈ RightStabiliser₃ φ
  rw [← infinitePlaceInclusion_diag_eq_scalar]
  exact fun g => h.cen w hw _ g
def fin (z : (Ad F)ˣ) : (IndependentRestatement.FiniteAdeles₅ F)ˣ := Units.map finitePartHom₂ z
theorem split [IsTotallyReal F] {φ : G F → ℂ} (h : IsCuspWt2 φ) (z : (Ad F)ˣ) (g : G F) :
    φ (g * scalar _ z) = φ (g * IndependentRestatement.finiteAdelicToAdelicGL2 (scalar _ (fin z))) := by
  have m := inf_inv h ((uf (fin z))⁻¹ * z) (by
    show ((uf (fin z))⁻¹).val.2 * z.val.2 = 1
    exact (fin z).inv_mul)
  have e : z = uf (fin z) * ((uf (fin z))⁻¹ * z) := by simp
  have m2 : φ (g * scalar _ (uf (fin z)) * scalar _ ((uf (fin z))⁻¹ * z)) = φ (g * scalar _ (uf (fin z))) := m _
  rw [jf_scalar_eq_scalar_uf, ← m2, mul_assoc, ← map_mul, ← e]
theorem rat_inv [IsTotallyReal F] {φ : G F → ℂ} (h : IsCuspWt2 φ) (a : Fˣ) (g : G F) :
    φ (g * IndependentRestatement.finiteAdelicToAdelicGL2 (scalar _ (Units.map (algebraMap F (IndependentRestatement.FiniteAdeles₅ F)).toMonoidHom a))) = φ g := by
  let z : (Ad F)ˣ := Units.map (algebraMap F (Ad F)).toMonoidHom a
  have e : fin z = Units.map (algebraMap F (IndependentRestatement.FiniteAdeles₅ F)).toMonoidHom a := Units.ext rfl
  rw [← e, ← split h, ← GeneralLinearGroup.scalar_commute]
  have : scalar (Fin 2) z = GeneralLinearGroup.map (algebraMap F (Ad F)) (scalar _ a) := by
    rw [GeneralLinearGroup.map_scalar]; rfl
  rw [this, h.inv]
theorem cont_scal : Continuous (GeneralLinearGroup.scalar (Fin 2) : (IndependentRestatement.FiniteAdeles₅ F)ˣ → GL (Fin 2) (IndependentRestatement.FiniteAdeles₅ F)) := by
  refine Continuous.units_map _ ?_
  show Continuous fun x : IndependentRestatement.FiniteAdeles₅ F => Matrix.scalar (Fin 2) x
  simp only [Matrix.scalar_apply]
  exact Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)
theorem cont_det : Continuous (GeneralLinearGroup.det : GL (Fin 2) (IndependentRestatement.FiniteAdeles₅ F) → (IndependentRestatement.FiniteAdeles₅ F)ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.matrix_det Units.continuous_val
  · have : (fun g : GL (Fin 2) (IndependentRestatement.FiniteAdeles₅ F) => ((GeneralLinearGroup.det g)⁻¹ : (IndependentRestatement.FiniteAdeles₅ F)ˣ).val) =
        fun g => (g⁻¹).val.det := funext fun g => by rw [← map_inv]; rfl
    show Continuous fun g : GL (Fin 2) (IndependentRestatement.FiniteAdeles₅ F) => ((GeneralLinearGroup.det g)⁻¹ : (IndependentRestatement.FiniteAdeles₅ F)ˣ).val
    rw [this]
    exact Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
theorem fin_quot (hA : Alg) (hC : Cls) [IsTotallyReal F] (Q : Quat F) (H : Subgroup (IndependentRestatement.FiniteAdeles₅ F)ˣ) (ho : IsOpen (H : Set (IndependentRestatement.FiniteAdeles₅ F)ˣ))
    (hF : ∀ a : Fˣ, Units.map (algebraMap F (IndependentRestatement.FiniteAdeles₅ F)).toMonoidHom a ∈ H) : Finite ((IndependentRestatement.FiniteAdeles₅ F)ˣ ⧸ H) := by
  have nt : Nontrivial (IndependentRestatement.FiniteAdeles₅ F) := by
    obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl F) := by
      obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
      exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
    exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
  let K : Subgroup (FiniteAdelicGL2 F) := H.comap GeneralLinearGroup.det
  have hK : IsOpen (K : Set (FiniteAdelicGL2 F)) := ho.preimage cont_det
  obtain ⟨X, hX⟩ := (hC F Q).1 K hK
  refine Finite.of_surjective (fun y : X => ((GeneralLinearGroup.det y.1 : (IndependentRestatement.FiniteAdeles₅ F)ˣ) : (IndependentRestatement.FiniteAdeles₅ F)ˣ ⧸ H)) fun t => ?_
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨x, hx⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) t
  obtain ⟨_, ⟨d, rfl⟩, y, hy, k, hk, e⟩ := hX x
  refine ⟨⟨y, hy⟩, QuotientGroup.eq.2 ?_⟩
  have hd : (Q.ι d.val).det = algebraMap F _ (Q.reducedNorm₂ d.val) := ((hA F Q).2.1 d.val).2.1
  have hn : Q.reducedNorm₂ d.val ≠ 0 := fun h0 => by
    have h1 : (GeneralLinearGroup.det (Q.u d)).val = 0 := by
      show (Q.ι d.val).det = 0
      rw [hd, h0, map_zero]
    exact (GeneralLinearGroup.det (Q.u d)).ne_zero h1
  have e1 : GeneralLinearGroup.det (Q.u d) = Units.map (algebraMap F (IndependentRestatement.FiniteAdeles₅ F)).toMonoidHom (Units.mk0 _ hn) := Units.ext hd
  have e2 : (GeneralLinearGroup.det y)⁻¹ * t = GeneralLinearGroup.det (Q.u d) * GeneralLinearGroup.det k := by
    rw [← hx, e, map_mul, map_mul]
    simp [mul_comm, mul_assoc]
  rw [e2, e1]
  exact H.mul_mem (hF _) hk
def act : (IndependentRestatement.FiniteAdeles₅ F)ˣ →* Module.End ℂ (G F → ℂ) where
  toFun t := { toFun := tr (GeneralLinearGroup.scalar _ t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun φ => funext fun x => by simp [tr]
  map_mul' a b := LinearMap.ext fun φ => funext fun x => by
    show φ (x * IndependentRestatement.finiteAdelicToAdelicGL2 (GeneralLinearGroup.scalar _ (a * b))) =
      φ (x * IndependentRestatement.finiteAdelicToAdelicGL2 (GeneralLinearGroup.scalar _ a) * IndependentRestatement.finiteAdelicToAdelicGL2 (GeneralLinearGroup.scalar _ b))
    rw [map_mul, map_mul, mul_assoc]
theorem S2_le (hA : Alg) (hC : Cls) [IsTotallyReal F] (Q : Quat F) : IndependentRestatement.S2 F ≤ M.S2 F := by
  rw [S2_eq]
  intro φ (h : IsCuspWt2 φ)
  let H : Subgroup (IndependentRestatement.FiniteAdeles₅ F)ˣ := (FiniteAdelicStabiliser φ).comap (GeneralLinearGroup.scalar _)
  have : Finite ((IndependentRestatement.FiniteAdeles₅ F)ˣ ⧸ H) := fin_quot hA hC Q H ((isOpen_finiteAdelicStabiliser h).preimage cont_scal) fun a g => rat_inv h a g
  obtain ⟨I, _, y, e, hy⟩ := QuaternionJacquetLanglands.SchurMultiplicityOne.fourier act H φ (fun t ht => funext fun x => ht x) (Sub F) h
    fun z ψ hψ => tr_form hψ _
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : y i = 0
  · rw [h0]; exact Submodule.zero_mem _
  refine Submodule.subset_span (to_gen (hy i).1 h0 fun z => ?_)
  obtain ⟨c, hc⟩ := (hy i).2 (fin z)
  refine ⟨c, fun g => ?_⟩
  rw [diag_eq, GeneralLinearGroup.scalar_commute, split (hy i).1]
  exact congrFun hc g
theorem S2_eq_M (hA : Alg) (hC : Cls) [IsTotallyReal F] (Q : Quat F) : IndependentRestatement.S2 F = M.S2 F :=
  le_antisymm (S2_le hA hC Q) M_le
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
section
open NumberField IsDedekindDomain Matrix TensorProduct
open scoped Quaternion Classical
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
open QuaternionJacquetLanglands.IndependentRestatement
section
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D]
  (ι : IndependentRestatement.FiniteAdeles₅ F ⊗[F] D ≃ₐ[IndependentRestatement.FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (IndependentRestatement.FiniteAdeles₅ F))
theorem psi (τ : F →+* ℝ) (h : letI := τ.toAlgebra; Nonempty ((ℝ ⊗[F] D) ≃ₐ[ℝ] Quaternion ℝ)) :
    ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a := by
  letI := τ.toAlgebra
  obtain ⟨E⟩ := h
  refine ⟨(E : (ℝ ⊗[F] D) →+* ℍ[ℝ]).comp (Algebra.TensorProduct.includeRight : D →ₐ[F] ℝ ⊗[F] D).toRingHom, fun a => ?_⟩
  have e1 : (Algebra.TensorProduct.includeRight : D →ₐ[F] ℝ ⊗[F] D) (algebraMap F D a) = algebraMap ℝ (ℝ ⊗[F] D) (τ a) := by
    rw [AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply F ℝ (ℝ ⊗[F] D) a
  show E ((Algebra.TensorProduct.includeRight : D →ₐ[F] ℝ ⊗[F] D) (algebraMap F D a)) = _
  rw [e1, AlgEquiv.commutes]
  rfl
def iD : D →ₐ[F] Matrix (Fin 2) (Fin 2) (IndependentRestatement.FiniteAdeles₅ F) :=
  (ι.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight
theorem iD_ap (d : D) : iD ι d = ι (1 ⊗ₜ d) := rfl
theorem iD_span : Submodule.span (IndependentRestatement.FiniteAdeles₅ F) (Set.range (iD ι)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := ι.surjective x
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul a d =>
    have : a ⊗ₜ[F] d = a • ((1 : IndependentRestatement.FiniteAdeles₅ F) ⊗ₜ[F] d) := by simp [TensorProduct.smul_tmul']
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
end
@[reducible] def mkQ {F : Type} [Field F] [NumberField F] (D : Type) [DivisionRing D] [Algebra F D] [c : Algebra.IsCentral F D]
    (h4 : Module.finrank F D = 4) (ι : IndependentRestatement.FiniteAdeles₅ F ⊗[F] D ≃ₐ[IndependentRestatement.FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (IndependentRestatement.FiniteAdeles₅ F))
    (hq : ∀ τ : F →+* ℝ, ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a) : Quat F where
  D := D
  central := c
  dim := h4
  ι := iD ι
  span := iD_span ι
  φ w := (hq (AutomorphicRepresentationsGL.reE w)).choose
  φ_alg w a := (hq (AutomorphicRepresentationsGL.reE w)).choose_spec a
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
section
open NumberField IsDedekindDomain Matrix TensorProduct
open scoped Quaternion Classical
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
open QuaternionJacquetLanglands.IndependentRestatement
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D]
  (ι : IndependentRestatement.FiniteAdeles₅ F ⊗[F] D ≃ₐ[IndependentRestatement.FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (IndependentRestatement.FiniteAdeles₅ F))
def RightStabiliser (f : FiniteAdelicGL2 F → ℂ) : Subgroup (FiniteAdelicGL2 F) where
  carrier := {k | ∀ g, f (g * k) = f g}
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  one_mem' g := by simp
  inv_mem' {a} ha g := by
    have := ha (g * a⁻¹)
    simpa using this.symm
theorem sd_smooth {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ IndependentRestatement.SmoothQuaternionicForms ι) : IsOpen (RightStabiliser f : Set (FiniteAdelicGL2 F)) := by
  obtain ⟨-, U, hU⟩ := hf
  exact Subgroup.isOpen_mono (H₁ := U.toSubgroup) (H₂ := RightStabiliser f) (fun k hk g => hU k hk g) U.isOpen
theorem quaternionUnitsToFiniteAdelicGL2_val (d : Dˣ) : (quaternionUnitsToFiniteAdelicGL2 ι d).val = ι (1 ⊗ₜ d.val) := rfl
theorem quaternionForms_eq : IndependentRestatement.SmoothQuaternionicForms ι = M.QuaternionicForms ι := by
  have nt : Nontrivial (IndependentRestatement.FiniteAdeles₅ F) := by
    obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl F) := by
      obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
      exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
    exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
  apply le_antisymm
  · intro f hf
    refine Submodule.subset_span ⟨sd_smooth ι hf, fun d γ hγ g => ?_⟩
    have d0 : d ≠ 0 := by
      rintro rfl
      have : γ.val = 0 := by rw [hγ]; simp
      exact γ.ne_zero this
    have : γ = quaternionUnitsToFiniteAdelicGL2 ι (Units.mk0 d d0) := Units.ext hγ
    rw [this]
    exact hf.1 _ g
  · refine Submodule.span_le.2 fun f hf => ?_
    exact ⟨fun d x => hf.2 d.val _ rfl x, ⟨RightStabiliser f, hf.1⟩, fun u hu x => hu x⟩
theorem mem_detPart_iff_mem_determinantForms (f : IndependentRestatement.SmoothQuaternionicForms ι) : f ∈ detPart ι ↔ f.1 ∈ M.QuaternionicNormForms ι := by
  let dd : Submodule ℂ (FiniteAdelicGL2 F → ℂ) :=
    { carrier := {f | ∀ g g' : FiniteAdelicGL2 F, g.val.det = g'.val.det → f g = f g'}
      add_mem' := fun ha hb g g' h => by simp [ha g g' h, hb g g' h]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c _ ha g g' h => by simp [ha g g' h] }
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨quaternionForms_eq ι ▸ f.2, Submodule.subset_span fun g g' e => ?_⟩
    rw [hh, hh]
    congr 1
    exact Units.ext e
  · rintro ⟨-, h⟩
    have h2 : f.1 ∈ dd := by
      have : Submodule.span ℂ (dd : Set (FiniteAdelicGL2 F → ℂ)) = dd := Submodule.span_eq dd
      rw [← this]
      exact h
    choose x hx using GeneralLinearGroup.det_surjective (R := IndependentRestatement.FiniteAdeles₅ F) (n := Fin 2)
    refine ⟨fun u => f.1 (x u), fun g => h2 _ _ ?_⟩
    exact (congrArg Units.val (hx (GeneralLinearGroup.det g))).symm
theorem det_stable (g : FiniteAdelicGL2 F) (f : IndependentRestatement.SmoothQuaternionicForms ι) (hf : f ∈ detPart ι) : ρD ι g f ∈ detPart ι := by
  obtain ⟨h, hh⟩ := hf
  refine ⟨fun u => h (u * GeneralLinearGroup.det g), fun x => ?_⟩
  show f.1 (x * g) = _
  rw [hh, map_mul]
theorem iso (h2 : IndependentRestatement.S2 F = M.S2 F) (T : M.S2 F →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ)) (Ti : Function.Injective T)
    (Td : Disjoint (LinearMap.range T) (M.QuaternionicNormForms ι)) (Ts : LinearMap.range T ⊔ M.QuaternionicNormForms ι = M.QuaternionicForms ι)
    (Te : ∀ (φ φ' : M.S2 F) h, (∀ g, φ'.1 g = φ.1 (g * M.finiteAdelicInclusionGL2 F h)) → ∀ x, T φ' x = T φ (x * h)) :
    ∃ T : (IndependentRestatement.SmoothQuaternionicForms ι ⧸ detPart ι) ≃ₗ[ℂ] IndependentRestatement.S2 F, ∀ g (f : IndependentRestatement.SmoothQuaternionicForms ι),
      (T (Submodule.Quotient.mk (ρD ι g f)) : GT.G F → ℂ) =
      fun x => (T (Submodule.Quotient.mk f) : GT.G F → ℂ) (x * IndependentRestatement.finiteAdelicToAdelicGL2 g) := by
  let c : IndependentRestatement.S2 F ≃ₗ[ℂ] M.S2 F := LinearEquiv.ofEq _ _ h2
  have hT (φ) : T φ ∈ IndependentRestatement.SmoothQuaternionicForms ι := by
    rw [quaternionForms_eq, ← Ts]
    exact Submodule.mem_sup_left ⟨φ, rfl⟩
  let L0 : IndependentRestatement.S2 F →ₗ[ℂ] IndependentRestatement.SmoothQuaternionicForms ι := (T ∘ₗ c.toLinearMap).codRestrict (IndependentRestatement.SmoothQuaternionicForms ι) fun φ => hT _
  have L0a (φ) : (L0 φ).1 = T (c φ) := rfl
  let T' := (detPart ι).mkQ ∘ₗ L0
  have inj : Function.Injective T' := (injective_iff_map_eq_zero T').2 fun φ h => by
    have m : L0 φ ∈ detPart ι := (Submodule.Quotient.mk_eq_zero _).1 h
    have m2 := (mem_detPart_iff_mem_determinantForms ι _).1 m
    have z : T (c φ) = 0 := Submodule.disjoint_def.1 Td _ ⟨c φ, rfl⟩ m2
    have : c φ = 0 := Ti (by rw [z, map_zero])
    simpa using this
  have surj : Function.Surjective T' := fun q => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hf : f.1 ∈ LinearMap.range T ⊔ M.QuaternionicNormForms ι := by
      rw [Ts, ← quaternionForms_eq]; exact f.2
    obtain ⟨_, ⟨a, rfl⟩, n, hn, e⟩ := Submodule.mem_sup.1 hf
    refine ⟨c.symm a, (Submodule.Quotient.eq _).2 ((mem_detPart_iff_mem_determinantForms ι _).2 ?_)⟩
    have : (L0 (c.symm a) - f).1 = -n := by
      rw [Submodule.coe_sub, L0a, LinearEquiv.apply_symm_apply, ← e]
      abel
    rw [this]
    exact neg_mem hn
  let E := LinearEquiv.ofBijective T' ⟨inj, surj⟩
  refine ⟨E.symm, fun g f => ?_⟩
  set φ := E.symm (Submodule.Quotient.mk f) with hφ
  have hφ2 : T' φ = Submodule.Quotient.mk f := E.apply_symm_apply _
  have m' : tr g φ.1 ∈ IndependentRestatement.S2 F := (S2_eq (F := F)).ge (tr_form ((S2_eq (F := F)).le φ.2) g)
  let φ' : IndependentRestatement.S2 F := ⟨tr g φ.1, m'⟩
  have e1 : L0 φ' = ρD ι g (L0 φ) := Subtype.ext (funext fun x => Te (c φ) (c φ') g (fun _ => rfl) x)
  have key : E φ' = Submodule.Quotient.mk (ρD ι g f) := by
    show Submodule.Quotient.mk (L0 φ') = _
    rw [e1]
    have m : L0 φ - f ∈ detPart ι := (Submodule.Quotient.eq _).1 hφ2
    have := det_stable ι g _ m
    rw [map_sub] at this
    exact (Submodule.Quotient.eq _).2 this
  have : E.symm (Submodule.Quotient.mk (ρD ι g f)) = φ' := by
    rw [← key, LinearEquiv.symm_apply_apply]
  rw [this]
  rfl
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
section
open NumberField IsDedekindDomain Matrix TensorProduct
open scoped Quaternion Classical
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
open QuaternionJacquetLanglands.IndependentRestatement
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {D : Type} [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
  (h4 : Module.finrank F D = 4) (ι : IndependentRestatement.FiniteAdeles₅ F ⊗[F] D ≃ₐ[IndependentRestatement.FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (IndependentRestatement.FiniteAdeles₅ F))
  (hq : ∀ τ : F →+* ℝ, ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a)
omit [IsTotallyReal F] in
theorem mem_G (γ : FiniteAdelicGL2 F) : γ ∈ (mkQ D h4 ι hq).Γ ↔ ∃ d : Dˣ, γ = quaternionUnitsToFiniteAdelicGL2 ι d :=
  ⟨fun ⟨d, h⟩ => ⟨d, h.symm⟩, fun ⟨d, h⟩ => ⟨d, h.symm⟩⟩
theorem formsOfOpenLevel_eq_quaternionForms (hS : FormsAdmissibleSemisimple) : FormsOfOpenLevel (mkQ D h4 ι hq).Γ ℂ = IndependentRestatement.SmoothQuaternionicForms ι := by
  apply le_antisymm
  · intro f hf
    obtain ⟨K, hK, -, hf⟩ := ((hS F (mkQ D h4 ι hq)).1 f).1 hf
    exact ⟨fun d x => hf.1 _ ((mem_G h4 ι hq _).2 ⟨d, rfl⟩) x, ⟨K, hK⟩, fun u hu x => hf.2 u hu x⟩
  · intro f hf
    have m : f ∈ FormsOfLevel₃ (mkQ D h4 ι hq).Γ ℂ (RightStabiliser f) := ⟨fun γ hγ x => by
      obtain ⟨d, rfl⟩ := (mem_G h4 ι hq _).1 hγ
      exact hf.1 d x, fun k hk x => hk x⟩
    exact (le_iSup₂ (f := fun (K : Subgroup (FiniteAdelicGL2 F)) (_ : K ∈ {K : Subgroup (FiniteAdelicGL2 F) | IsOpen (K : Set (FiniteAdelicGL2 F))}) =>
      FormsOfLevel₃ (mkQ D h4 ι hq).Γ ℂ K) (RightStabiliser f) (sd_smooth ι hf)) m
include h4 hq in
theorem exists_invariant_isCompl (hS : FormsAdmissibleSemisimple) (W : Submodule ℂ (IndependentRestatement.SmoothQuaternionicForms ι)) (hW : ∀ g, ∀ x ∈ W, ρD ι g x ∈ W) :
    ∃ W' : Submodule ℂ (IndependentRestatement.SmoothQuaternionicForms ι), (∀ g, ∀ x ∈ W', ρD ι g x ∈ W') ∧ IsCompl W W' := by
  have e := formsOfOpenLevel_eq_quaternionForms h4 ι hq hS
  let W0 := W.map (IndependentRestatement.SmoothQuaternionicForms ι).subtype
  have le : W0 ≤ FormsOfOpenLevel (mkQ D h4 ι hq).Γ ℂ := by
    rw [e]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have st : ∀ g, ∀ f ∈ W0, SymplecticTransfer.rt g f ∈ W0 := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hW g x hx, rfl⟩
  obtain ⟨W', l', s', d', u'⟩ := ((hS F (mkQ D h4 ι hq)).2.2.1 W0 le st).2
  refine ⟨W'.comap (IndependentRestatement.SmoothQuaternionicForms ι).subtype, fun g x hx => s' g _ hx, ?_, ?_⟩
  · exact Submodule.disjoint_def.2 fun x h1 h2 =>
      Subtype.ext (Submodule.disjoint_def.1 d' x.1 ⟨x, h1, rfl⟩ h2)
  · refine codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x => ?_)
    have hx : x.1 ∈ W0 ⊔ W' := by rw [u', e]; exact x.2
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, eb⟩ := Submodule.mem_sup.1 hx
    have hbm : b ∈ IndependentRestatement.SmoothQuaternionicForms ι := e.le (l' hb)
    exact Submodule.mem_sup.2 ⟨a, ha, ⟨b, hbm⟩, hb, Subtype.ext eb⟩
include h4 hq in
theorem adm (hS : FormsAdmissibleSemisimple) (x : IndependentRestatement.SmoothQuaternionicForms ι) :
    ∃ K : Subgroup (FiniteAdelicGL2 F), (∀ k ∈ K, ρD ι k x = x) ∧ FiniteDimensional ℂ (fixedVectorsSubmodule (ρD ι) K) := by
  refine ⟨RightStabiliser x.1, fun k hk => Subtype.ext (funext hk), ?_⟩
  have fd : FiniteDimensional ℂ (FormsOfLevel₃ (mkQ D h4 ι hq).Γ ℂ (RightStabiliser x.1)) :=
    (hS F (mkQ D h4 ι hq)).2.1 _ (sd_smooth ι x.2)
  let m : fixedVectorsSubmodule (ρD ι) (RightStabiliser x.1) →ₗ[ℂ] FormsOfLevel₃ (mkQ D h4 ι hq).Γ ℂ (RightStabiliser x.1) :=
    LinearMap.codRestrict _ ((IndependentRestatement.SmoothQuaternionicForms ι).subtype ∘ₗ (fixedVectorsSubmodule (ρD ι) (RightStabiliser x.1)).subtype) fun y =>
      ⟨fun γ hγ z => by
        obtain ⟨d, rfl⟩ := (mem_G h4 ι hq _).1 hγ
        exact y.1.2.1 d z,
      fun k hk z => congrFun (congrArg Subtype.val (y.2 k hk)) z⟩
  exact FiniteDimensional.of_injective m fun a b h =>
    Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from
      congrArg (fun z : FormsOfLevel₃ (mkQ D h4 ι hq).Γ ℂ (RightStabiliser x.1) => z.1) h))
end
section
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D]
  (ι : IndependentRestatement.FiniteAdeles₅ F ⊗[F] D ≃ₐ[IndependentRestatement.FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (IndependentRestatement.FiniteAdeles₅ F))
theorem endo (hJ : ∀ (A : M.QuaternionicForms ι →ₗ[ℂ] M.QuaternionicForms ι), (∀ (f f' : M.QuaternionicForms ι) h, (∀ x, f'.1 x = f.1 (x * h)) →
      ∀ x, (A f').1 x = (A f).1 (x * h)) → ∀ W : Submodule ℂ (M.FiniteAdelicGLTwo F → ℂ), (∀ f ∈ W, ∀ h, (fun x => f (x * h)) ∈ W) →
      ∀ f : M.QuaternionicForms ι, f.1 ∈ W → (A f).1 ∈ W)
    (A : IndependentRestatement.SmoothQuaternionicForms ι →ₗ[ℂ] IndependentRestatement.SmoothQuaternionicForms ι) (hA : ∀ g x, A (ρD ι g x) = ρD ι g (A x)) (W : Submodule ℂ (IndependentRestatement.SmoothQuaternionicForms ι))
    (hW : ∀ g, ∀ x ∈ W, ρD ι g x ∈ W) (x : IndependentRestatement.SmoothQuaternionicForms ι) (hx : x ∈ W) : A x ∈ W := by
  let c : IndependentRestatement.SmoothQuaternionicForms ι ≃ₗ[ℂ] M.QuaternionicForms ι := LinearEquiv.ofEq _ _ (quaternionForms_eq ι)
  let A' : M.QuaternionicForms ι →ₗ[ℂ] M.QuaternionicForms ι := c.toLinearMap ∘ₗ A ∘ₗ c.symm.toLinearMap
  have eq : ∀ (f f' : M.QuaternionicForms ι) h, (∀ x, f'.1 x = f.1 (x * h)) → ∀ x, (A' f').1 x = (A' f).1 (x * h) := fun f f' h hf z => by
    have e : c.symm f' = ρD ι h (c.symm f) := Subtype.ext (funext hf)
    show (A (c.symm f')).1 z = (A (c.symm f)).1 (z * h)
    rw [e, hA]
    rfl
  have := hJ A' eq (W.map (IndependentRestatement.SmoothQuaternionicForms ι).subtype) (by
    rintro _ ⟨y, hy, rfl⟩ h
    exact ⟨_, hW h y hy, rfl⟩) (c x) ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := this
  have : y = A x := Subtype.ext (e.trans (by
    show (A (c.symm (c x))).1 = _
    rw [LinearEquiv.symm_apply_apply]))
  exact this ▸ hy
end
theorem statement (hJ : M.JacquetLanglandsWeightTwo) (hS : FormsAdmissibleSemisimple) (hA : Alg) (hC : Cls) : IndependentRestatement.Statement := by
  intro F _ _ _ D _ _ _ _ h1 h4 hq ι
  have hq' := fun τ => psi τ (hq τ)
  obtain ⟨⟨T, a, b, c, d⟩, e⟩ := hJ F D ι h1 hq'
  refine ⟨iso ι (S2_eq_M hA hC (mkQ D h4 ι hq')) T a b c d, fun V _ _ π hπ S T hS0 => ?_⟩
  exact exists_eq_smul_of_intertwining (ρD ι) π hπ S T hS0 (exists_invariant_isCompl h4 ι hq' hS) (endo ι e) (adm h4 ι hq' hS)
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
