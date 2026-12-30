import Gln.ArtinConjecture.AllFields.Lifts.PrincipalSeries.Defs
noncomputable section
namespace ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
open CategoryTheory TensorProduct Function
variable {Λ G Y : Type} [CommRing Λ] [Group G] [Group Y] {I : Ideal Λ} {D : Λ} {n m : ℕ} {M V V' B B' : Rep.{0} Λ G} {A A' : Rep.{0} Λ Y}

def Eqv (V V' : Rep.{0} Λ G) (f : V.V →ₗ[Λ] V'.V) : Prop := ∀ g, f ∘ₗ V.ρ g = V'.ρ g ∘ₗ f

def Eqv.hom {f} (h : Eqv V V' f) : V ⟶ V' := Rep.ofHom ⟨f, h⟩

def Same (V V' : Rep.{0} Λ G) : Prop := ∃ α : V.V ≃ₗ[Λ] V'.V, ∀ g x, α (V.ρ g x) = V'.ρ g (α x)

theorem built_mono (h : Built D M n V) (l : n ≤ m) : Built D M m V := by
  cases h with
  | base => exact .base _
  | step a b c => exact a.step b (c.trans_le l)

theorem built_trans (h : Built D M n V) (h' : Built D V m V') : Built D M (n + m) V' := by
  induction h' with
  | base => exact built_mono h (by omega)
  | step _ b c ih => exact ih.step b (by omega)

theorem raise_same (h : Raise I D n B B') (e : Same B V) (e' : Same B' V') : Raise I D (n + 2) V V' := by
  obtain ⟨M, ⟨β, hβ⟩, b⟩ := h
  obtain ⟨α, hα⟩ := e
  obtain ⟨γ, hγ⟩ := e'
  have i : Eqv V' B' γ.symm := fun g => LinearMap.ext fun x => γ.injective (by simp [hγ])
  have j : Eqv B' V' (D • γ.toLinearMap) := fun g => LinearMap.ext fun x => by simp [hγ]
  refine ⟨M, ⟨β.trans α, fun g x => ?_⟩, b.step (m := 1) 
    ⟨i.hom ≫ j.hom, .thru (fun _ => i.hom) (fun _ => j.hom) fun _ => Fin.sum_univ_one _, fun x => ?_⟩ (by omega)⟩
  · simpa [hα] using Submodule.smul_top_le_comap_smul_top I α.toLinearMap (hβ g x)
  · exact congrArg (D • ·) (γ.apply_symm_apply x)

theorem built_map (h : Built D M n V) (F : Rep.{0} Λ G → Rep.{0} Λ Y) (Φ : ∀ V V' : Rep.{0} Λ G, (V.V →ₗ[Λ] V'.V) →ₗ[Λ] (F V).V →ₗ[Λ] (F V').V)
    (one : ∀ V, Φ V V .id = .id) (mul : ∀ V V' V'' f g, Φ V V'' (f ∘ₗ g) = Φ V' V'' f ∘ₗ Φ V V' g)
    (eqv : ∀ V V' f, Eqv V V' f → Eqv _ _ (Φ V V' f)) : Built D (F M) n (F V) := by
  have (V V' : Rep.{0} Λ G) (f : V ⟶ V') : ∃ f' : F V ⟶ F V', ∀ x, f'.hom x = Φ V V' f.hom.1 x := ⟨(eqv _ _ _ f.hom.2).hom, fun _ => rfl⟩
  choose Ψ hΨ using this
  have cmp {V V' V'' : Rep.{0} Λ G} (f : V ⟶ V') (g : V' ⟶ V'') : Ψ _ _ f ≫ Ψ _ _ g = Ψ _ _ (f ≫ g) := by ext; simp [hΨ, mul]
  have tow {M V : Rep.{0} Λ G} {m φ} (t : Fn.Tower M m V φ) : Fn.Tower (F M) m (F V) (Ψ _ _ φ) := by
    induction t with
    | @thru _ _ φ a b e =>
      have : ∑ l, (b l).hom.1 ∘ₗ (a l).hom.1 = φ.hom.1 := LinearMap.ext fun x => (LinearMap.sum_apply ..).trans (e x)
      exact .thru (fun l => Ψ _ _ (a l)) (fun l => Ψ _ _ (b l)) fun x => by simpa [hΨ, mul] using congrArg (Φ _ _ · x) this
    | coker f g r s _ a b c d e ih =>
      refine .coker (Ψ _ _ f) (Ψ _ _ g) (Φ _ _ r) (Φ _ _ s) ih (fun x => ?_) (fun x => ?_) (fun x => ?_) (by rw [cmp, cmp, d]) (by rw [cmp, cmp, e])
      · simpa [hΨ, one, mul] using congrArg (Φ _ _ · x) (show r ∘ₗ f.hom.1 = .id from LinearMap.ext a)
      · simpa [hΨ, one, mul] using congrArg (Φ _ _ · x) (show g.hom.1 ∘ₗ s = .id from LinearMap.ext b)
      · simpa [hΨ, one, mul] using congrArg (Φ _ _ · x) (show f.hom.1 ∘ₗ r + s ∘ₗ g.hom.1 = .id from LinearMap.ext c)
  induction h with
  | base => exact .base _
  | step _ b c ih =>
    obtain ⟨φ, t, e⟩ := b
    exact ih.step ⟨_, tow t, fun x => by simp [hΨ, one, show φ.hom.1 = D • .id from LinearMap.ext e]⟩ c

abbrev restrictionTensor (e : G →* Y) (A : Rep.{0} Λ Y) (B : Rep.{0} Λ G) : Rep.{0} Λ G := .of (Representation.tprod (A.ρ.comp e) B.ρ)

theorem raise_restrictionTensor (e : G →* Y) (h : Raise I D n A A') (h' : Raise I D m B B') : Raise I D (n + m) (restrictionTensor e A B) (restrictionTensor e A' B') := by
  obtain ⟨L, ⟨α, hα⟩, a⟩ := h
  obtain ⟨M, ⟨β, hβ⟩, b⟩ := h'
  refine ⟨restrictionTensor e L M, ⟨TensorProduct.congr α β, fun g x => ?_⟩, built_trans
    (built_map a (restrictionTensor e · M) (fun _ _ => LinearMap.rTensorHom M.V) (fun _ => LinearMap.rTensor_id ..) (fun _ _ _ => LinearMap.rTensor_comp _)
      fun _ _ f h g => ext' fun x y => congrArg (· ⊗ₜ[Λ] M.ρ g y) (LinearMap.congr_fun (h (e g)) x))
    (built_map b (restrictionTensor e A') (fun _ _ => LinearMap.lTensorHom A'.V) (fun _ => LinearMap.lTensor_id ..) (fun _ _ _ => LinearMap.lTensor_comp _)
      fun _ _ f h g => ext' fun x y => congrArg (A'.ρ (e g) x ⊗ₜ[Λ] ·) (LinearMap.congr_fun (h g) y))⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
  | tmul x y =>
    have a := Submodule.smul_top_le_comap_smul_top I ((mk Λ A.V B.V).flip (β (M.ρ g y))) (hα (e g) x)
    have b := Submodule.smul_top_le_comap_smul_top I (mk Λ A.V B.V (A.ρ (e g) (α x))) (hβ g y)
    rw [Submodule.mem_comap] at a b
    simpa [sub_tmul, tmul_sub] using add_mem a b

open ArtinAllFields.Cx.Ind (IsInd comb)
variable [TopologicalSpace Y] {H : Subgroup Y} {χ : H →* Λˣ}

variable (χ A) in
structure IsMod (k : A.V →ₗ[Λ] Y → Λ) : Prop where
  tower : ∃ U : ℕ → Subgroup Y, Cx.Ind.Tower U
  cl : IsClosed (H : Set Y)
  lc : IsLocallyConstant χ
  inj : Injective k
  ind : ∀ l, IsInd χ (k l)
  surj : ∀ φ, IsInd χ φ → ∃ l, k l = φ
  left : ∀ g l y, k (A.ρ g l) y = k l (g⁻¹ * y)

theorem IsMod.same [IsTopologicalGroup Y] {k} (h : IsMod A χ k) (c : G →* Y) (σ : V.V →ₗ[Λ] Y → B.V) (inj : Injective σ) (ind : ∀ v, IsInd χ (σ v))
    (pure : ∀ l b, ∃ v, ∀ y, σ v y = k l y • b) (left : ∀ g v y, σ (V.ρ g v) y = B.ρ g (σ v ((c g)⁻¹ * y))) : Same (restrictionTensor c A B) V := by
  obtain ⟨U, t⟩ := h.tower
  obtain ⟨ι, e, he, -, bas⟩ := t.exists_basis h.cl h.lc ∅ .univ
  choose l hl using fun i => h.surj _ (he i)
  choose P hP using pure
  obtain ⟨E, hE⟩ : ∃ E : A.V ⊗[Λ] B.V →ₗ[Λ] V.V, ∀ l b y, σ (E (l ⊗ₜ b)) y = k l y • b := by
    refine ⟨lift (LinearMap.mk₂ Λ P ?_ ?_ ?_ ?_), hP⟩ <;> exact fun _ _ _ => inj (funext fun y => by simp [hP, add_smul, smul_smul, mul_comm])
  let J : (ι →₀ B.V) →ₗ[Λ] A.V ⊗[Λ] B.V := Finsupp.lsum Λ fun i => TensorProduct.mk Λ _ _ (l i)
  have EJ : σ ∘ₗ E ∘ₗ J = comb e := by ext i b y; simp [J, hE, hl]
  have sJ (x) : x ∈ LinearMap.range J := by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y a b => exact add_mem a b
    | tmul x b =>
      obtain ⟨w, hw⟩ := (bas Λ).2 _ (h.ind x) nofun
      have : ∑ i ∈ w.support, w i • l i = x := h.inj (funext fun y => by simp [← hw y trivial, Cx.Ind.comb_apply, hl, mul_comm])
      rw [← this, sum_tmul]
      exact sum_mem fun i _ => ⟨.single i (w i • b), by simp [J, smul_tmul]⟩
  refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_, fun v => ?_⟩, fun g => ?_⟩
  · obtain ⟨w, rfl⟩ := sJ x
    rw [(bas B.V).1 w (by simp [← EJ, z]), map_zero]
  · obtain ⟨w, hw⟩ := (bas B.V).2 _ (ind v) nofun
    exact ⟨J w, inj (funext fun y => by rw [← hw y trivial, ← EJ]; rfl)⟩
  · exact LinearMap.congr_fun (show E ∘ₗ (restrictionTensor c A B).ρ g = V.ρ g ∘ₗ E from ext' fun x b => inj (funext fun y => by simp [hE, left, h.left]))

end ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
