import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowProductModule
noncomputable section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.PatchedKunneth.Row
open CategoryTheory Ch _root_.ArtinAllFields.Cx
attribute [local instance] Dat.a Dat.m Dat.a₁ Dat.m₁ Dat.a₂ Dat.m₂
variable {p N M n n' : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))

theorem exists_chains (𝔅 : Set (GA K N × H × R)) (V : RepCochainComplex R H) : ∃ P : ∀ 𝒜, Pres (M := fun a => (sysOf X S 𝔅 (V.X a) 𝒜).Ch) .univ
    (fun a => change (V.d a (a + 1)).hom.toLinearMap _ _) 0 ((tot (chains X S 𝔅 𝒜)).obj V),
    (∀ {𝒜 𝒜'} (le : 𝒜' ⊆ 𝒜), (P 𝒜).Lies (P 𝒜') (fun _ => Sys.map _ _ id id) ((totMap (chainsRestrict X S 𝔅 le)).app V)) ∧
    ∀ {𝒜}, X.IsSupp S 𝒜 → ∀ T : Oper N R X S, (P 𝒜).Lies (P 𝒜) (fun _ => T.lin _ 𝒜) ((totMap (T.nat 𝔅 𝒜)).app V) := by
  have c (a 𝒜) : IsChange (V.d a (a + 1)).hom.toLinearMap (sysOf X S 𝔅 (V.X a) 𝒜) (sysOf X S 𝔅 (V.X (a + 1)) 𝒜) :=
    Face.isChange_sys _ (fun f m => (indMap 𝔅 (V.d a (a + 1)) ⟨f, m⟩).2) 𝒜
  choose P e using fun 𝒜 => exists_presTot (M := fun a => (sysOf X S 𝔅 (V.X a) 𝒜).Ch) (δ := fun a => change (V.d a (a + 1)).hom.toLinearMap _ _) (chains X S 𝔅 𝒜) V
    (fun _ => X.valid_sys.isDifferentialGraded₂) (fun a => (c a 𝒜).isHom X.valid_sys X.valid_sys) (fun _ => .refl _) fun a =>
      (Category.id_comp _).trans ((congrArg (IsDifferentialGraded.toHom _ _) (map_eq_change (c a 𝒜))).trans (Category.comp_id _).symm)
  have key {𝒜 𝒜'} (τ : chains X S 𝔅 𝒜 ⟶ chains X S 𝔅 𝒜') (f : ∀ a, (sysOf X S 𝔅 (V.X a) 𝒜).Ch →ₗ[R] (sysOf X S 𝔅 (V.X a) 𝒜').Ch)
      (h : ∀ a, IsHom 0 (f a) ∧ τ.app (V.X a) = IsDifferentialGraded.toHom _ _ (f a)) : (P 𝒜).Lies (P 𝒜') (fun a => f a) ((totMap τ).app V) := fun a n x g => by
    refine ⟨g.map (f a) (h a).1.deg (by simp), ?_⟩
    obtain ⟨i, y, q, rfl⟩ := g.val (R := R) X.valid_sys.isDifferentialGraded₂
    beta_reduce
    rw [← IsDifferentialGraded.val_toHom _ X.valid_sys.isDifferentialGraded₂ (h a).1, e 𝒜 q, e 𝒜' q, ← (h a).2]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (totOf_totMap (V := V) (a := a) (b := i) (n := n) τ)) y
  exact ⟨P, fun le => key _ _ fun a => ⟨isHom_sysOf X S 𝔅 (𝟙 (V.X a)) le, rfl⟩, fun h T => key _ _ fun _ => lin_spec T h⟩

theorem nat_linear (𝔅 : Set (GA K N × H × R)) (V : RepCochainComplex R H) : IsLinearMap R fun T : Oper N R X S => (totMap (T.nat 𝔅 ∅)).app V := by
  refine ⟨fun T T' => ?_, fun r T => ?_⟩
  · rw [show (T + T').nat 𝔅 ∅ = T.nat 𝔅 ∅ + T'.nat 𝔅 ∅ from NatTrans.ext (funext fun _ => (on_linear supp_empty).1 T T'), totMap_add]; rfl
  · rw [show (r • T).nat 𝔅 ∅ = r • T.nat 𝔅 ∅ from NatTrans.ext (funext fun _ => (on_linear supp_empty).2 r T), totMap_smul]; rfl

variable {S} [IsSt p R]

theorem projective_functionChainComplex_flagged {δ : Fin N → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) {𝒜} (h : X.IsSupp S 𝒜) (k) : Module.Projective R ((functionChainComplex X S (X.principalSeriesAt R S δ) 𝒜).X k) :=
  have v : (X.ord S δ 𝒜 R).Valid := X.valid_sys
  have := v.projective fun s _ => have := (X.free_stalk c h h s).1; .of_free
  .of_split (v.isDifferentialGraded₂.val k) (pr v.isDifferentialGraded₂ k) (LinearMap.ext (degreeProjection_val _ k))

theorem proj_tot {δ : Fin N → (Af K)ˣ →* Rˣ} (c : IsChar p S δ) {B : Blk N M K} (le : B.V ⊆ S) {V : RepCochainComplex R (GA K M)} (md : ∀ k, IsMod B.V (V.X k)) (𝒜 k) :
    Module.Projective R (((tot (chains X S (parRel X S δ B) 𝒜)).obj V).X k) := by
  have fr (i j) : Module.Free R ((((onComplexes (chains X S (parRel X S δ B) 𝒜)).obj V).X i).X j) :=
    ExactFreeChains.free_chains X (ExactFreeChains.off_par X δ B) (fun _ ⟨_, _, e⟩ => e ▸ Units.isUnit _) (isMod_par X c.lev.finite c.nil c.smooth le (md i)).free j
  exact @ExactFreeChains.projective_total R _ ((onComplexes (chains X S (parRel X S δ B) 𝒜)).obj V) (fun i j => ModuleCat.projective_of_free (fr i j).chooseBasis) k

variable (b : Bool) [NeZero n] [NeZero n'] {δ : Fin (n + n') → (Af K)ˣ →* Rˣ} {δ₁ : Fin n → (Af K)ˣ →* Rˣ} {δ₂ : Fin n' → (Af K)ˣ →* Rˣ} (c : IsChar p S δ)
  (e₁ : δ ∘ Fin.castAdd n' = δ₁) (e₂ : δ ∘ Fin.natAdd n = δ₂)

theorem Dat.stage (D : Dat n n' R X S) (proj : ∀ k, Module.Projective R ((functionChainComplex X S D.π₀ ∅).X k) ∧ Module.Projective R ((functionChainComplex X S D.π₂ ∅).X k) ∧
    Module.Projective R ((functionChainComplex X S D.π (X.allow S (Face.types n n' ∅))).X k))
    {Bd : Oper (n + n') R X S → ℕ → (ℕ → Oper n R X S) → (ℕ → Oper n' R X S) → Prop} (hb : ∀ T len T₁ T₂, Bd T len T₁ T₂ →
      Htpy R (-(deg K * (n * n') : ℕ)) (D.e b ∘ₗ D.op b T) ((∑ a ∈ Finset.range len, D.op₂ (T₁ a) (T₂ a)) ∘ₗ D.e b)) :
    IsStage n n' X S b (Y := functionChainComplex X S D.π (X.allow S (Face.types n n' {b})))
    (Y' := functionChainComplex X S D.π (X.allow S (Face.types n n' ∅))) (IsDifferentialGraded.toHom _ _ (D.r b)) (·.on _ _) (·.on D.π₀ ∅) (·.on D.π₂ ∅)
    {z | HasCen X S D.π₀ {z}} {z | HasCen X S D.π₂ {z}} Bd := by
  have B : Big (D := fun _ => D) (.id R) 0 D D fun _ => .zero := by
    refine ⟨fun _ => .one, fun _ => .one, .zero, .one, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_, fun _ => by rw [Mor.one_z]; exact Function.bijective_id,
      by rw [Mor.one_tensor₂]; exact Function.bijective_id⟩ <;> refine ⟨?_, _, 1, mul_one _, ?_⟩ <;> simp [Mor.one, Mor.zero]
  let u : Mor (.id R) D D := .zero
  obtain ⟨PT, ht⟩ := (presentationOfComplex X.valid_sys.isDifferentialGraded₂ fun _ => change_zero u.c₁).left (N := (Face.low X S D.π₂).Ch) X.valid_sys.isDifferentialGraded₂ (δ' := fun _ => u.tn)
    fun _ x y => (u.tn_tmul_eq_change_tmul x y).trans (congrArg (_ ⊗ₜ[R] ·) (LinearMap.congr_fun change_id y))
  have z (E) (_ : ℤ) : u.y E = 0 := change_zero (u.cy E)
  refine B.stage (by rintro _ ⟨z, h, rfl⟩; exact h z rfl) (by rintro _ ⟨z, h, rfl⟩; exact h z rfl) (presentationOfComplex (D.dgZ b) fun _ => change_zero (u.cz b))
    (presentationOfComplex X.valid_sys.isDifferentialGraded₂ (z _)) (presentationOfComplex X.valid_sys.isDifferentialGraded₂ (z _)) PT (lies_presentationOfComplex _ _ _ _ (D.exact b).2.1) (fun T => ?_) (fun T₁ T₂ => ?_)
    (on_linear supp_empty) (on_linear supp_empty) proj (by simpa only [Dat.sum, push_self] using hb)
  · rw [(lin_spec T (X.isSupp_allow D.step.lev)).2]
    exact lies_presentationOfComplex _ _ _ _ (lin_spec T (X.isSupp_allow D.step.lev)).1
  · rw [(lin_spec T₁ supp_empty).2, (lin_spec T₂ supp_empty).2]
    exact ht (fun _ => T₁.lin D.π₀ ∅) _ _ (lies_presentationOfComplex _ _ _ _ (lin_spec T₁ supp_empty).1) (lin_spec T₂ supp_empty).1

include c e₁ e₂

theorem stage_ord : IsStage n n' X S b (Y := functionChainComplex X S (X.principalSeriesAt R S δ) (X.allow S (Face.types n n' {b})))
    (Y' := functionChainComplex X S (X.principalSeriesAt R S δ) (X.allow S (Face.types n n' ∅))) (Ch.IsDifferentialGraded.toHom _ _ (Ch.Sys.map _ _ id id)) (·.on _ _)
    (·.on (X.principalSeriesAt R S δ₁) ∅) (·.on (X.principalSeriesAt R S δ₂) ∅) {z | HasCen X S (X.principalSeriesAt R S δ₁) {z}} {z | HasCen X S (X.principalSeriesAt R S δ₂) {z}}
    (Oper.HasBdAt b δ δ₁ δ₂) := by
  subst e₁ e₂
  exact (flaggedDatum X c).stage X b (hb := fun T _ _ _ h => h ((flaggedDatum X c).op b T) (LinearMap.ext ((flaggedDatum X c).i_op b T))) fun k =>
    ⟨projective_functionChainComplex_flagged X (char_comp c _) supp_empty k, projective_functionChainComplex_flagged X (char_comp c _) supp_empty k, projective_functionChainComplex_flagged X c (X.isSupp_allow c.lev) k⟩

variable {B : Blk (n + n') M K} (le : B.V ⊆ S) {V : RepCochainComplex R (GA K M)} (md : ∀ k, IsMod B.V (V.X k))
include le md
set_option maxHeartbeats 600000

theorem stage_left {B' : Blk n M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) :
    IsStage n n' X S b ((totMap (chainsRestrict X S (parRel X S δ B) (Face.allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.empty_subset {b})))).app V)
      (fun T => (totMap (T.nat _ _)).app V) (fun T => (totMap (T.nat (parRel X S δ₁ B') ∅)).app V) (·.on (X.principalSeriesAt R S δ₂) ∅)
      {z | ∀ k, HasCen X S (indSub (parRel X S δ₁ B') (V.X k)) {z}} {z | HasCen X S (X.principalSeriesAt R S δ₂) {z}} := by
  obtain ⟨P, res, op⟩ := exists_chains X S (parRel X S δ B) V
  obtain ⟨P', -, op'⟩ := exists_chains X S (parRel X S δ₁ B') V
  have big := exists_big X c (.left le B' hV ho) V (𝒵₁ := {z | ∀ k, HasCen X S (indSub (parRel X S δ₁ B') (V.X k)) {z}}) (𝒵₂ := {z | HasCen X S (X.principalSeriesAt R S δ₂) {z}})
  subst e₁ e₂
  obtain ⟨D₀, D', ⟨G⟩, c₁, c₂⟩ := big (fun a z h => h a z rfl) fun _ z h => h z rfl
  obtain ⟨PT, ht⟩ := (P' ∅).left (N := (X.ord S (δ ∘ Fin.natAdd n) ∅ R).Ch) X.valid_sys.isDifferentialGraded₂
    (δ' := fun a => TensorProduct.map (change (V.d a (a + 1)).hom.toLinearMap _ _) (change .id _ _))
    fun a x y => by rw [TensorProduct.map_tmul, change_id, LinearMap.id_apply]
  replace ht (T₁ : Oper n R X S) (T₂ : Oper n' R X S) := ht (fun _ => T₁.lin _ ∅) _ _ (op' supp_empty T₁) (lin_spec T₂ supp_empty).1
  obtain ⟨Z, ⟨PZ⟩⟩ := exists_ends X c (.left le B' hV ho) V b
  have le' : B'.V ⊆ S := hV ▸ le
  have md' : ∀ k, IsMod B'.V (V.X k) := hV ▸ md
  refine G.stage c₁ c₂ PZ (P (X.allow S (Face.types n n' {b}))) (P (X.allow S (Face.types n n' ∅))) PT ?_ ?_ (fun T₁ T₂ => ?_) ?_ ?_ (fun k => ?_) fun _ _ _ _ => False.elim
  · exact res (Face.allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.empty_subset {b}))
  · exact op (𝒜 := X.allow S (Face.types n n' {b})) (X.isSupp_allow c.lev)
  · rw [(lin_spec T₂ supp_empty).2]; exact ht T₁ T₂
  · exact nat_linear X S _ V
  · exact on_linear supp_empty
  · exact ⟨proj_tot X (char_comp c (Fin.castAdd n')) le' md' ∅ k, projective_functionChainComplex_flagged X (char_comp c (Fin.natAdd n)) supp_empty k, proj_tot X c le md _ k⟩

theorem stage_right {B' : Blk n' M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v) :
    IsStage n n' X S b ((totMap (chainsRestrict X S (parRel X S δ B) (Face.allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.empty_subset {b})))).app V)
      (fun T => (totMap (T.nat _ _)).app V) (·.on (X.principalSeriesAt R S δ₁) ∅) (fun T => (totMap (T.nat (parRel X S δ₂ B') ∅)).app V)
      {z | HasCen X S (X.principalSeriesAt R S δ₁) {z}} {z | ∀ k, HasCen X S (indSub (parRel X S δ₂ B') (V.X k)) {z}} := by
  obtain ⟨P, res, op⟩ := exists_chains X S (parRel X S δ B) V
  obtain ⟨P', -, op'⟩ := exists_chains X S (parRel X S δ₂ B') V
  have big := exists_big X c (.right le B' hV ho) V (𝒵₂ := {z | ∀ k, HasCen X S (indSub (parRel X S δ₂ B') (V.X k)) {z}}) (𝒵₁ := {z | HasCen X S (X.principalSeriesAt R S δ₁) {z}})
  subst e₁ e₂
  obtain ⟨D₀, D', ⟨G⟩, c₁, c₂⟩ := big (fun _ z h => h z rfl) fun a z h => h a z rfl
  obtain ⟨PT, ht⟩ := (P' ∅).right (N := (X.ord S (δ ∘ Fin.castAdd n') ∅ R).Ch) X.valid_sys.isDifferentialGraded₂
    (δ' := fun a => TensorProduct.map (change .id _ _) (change (V.d a (a + 1)).hom.toLinearMap _ _))
    fun a x y => by rw [TensorProduct.map_tmul, change_id, LinearMap.id_apply]
  replace ht (T₁ : Oper n R X S) (T₂ : Oper n' R X S) := ht (fun _ => T₂.lin _ ∅) _ _ (op' supp_empty T₂) (lin_spec T₁ supp_empty).1
  obtain ⟨Z, ⟨PZ⟩⟩ := exists_ends X c (.right le B' hV ho) V b
  have le' : B'.V ⊆ S := hV ▸ le
  have md' : ∀ k, IsMod B'.V (V.X k) := hV ▸ md
  refine G.stage c₁ c₂ PZ (P (X.allow S (Face.types n n' {b}))) (P (X.allow S (Face.types n n' ∅))) PT ?_ ?_ (fun T₁ T₂ => ?_) ?_ ?_ (fun k => ?_) fun _ _ _ _ => False.elim
  · exact res (Face.allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.empty_subset {b}))
  · exact op (𝒜 := X.allow S (Face.types n n' {b})) (X.isSupp_allow c.lev)
  · rw [(lin_spec T₁ supp_empty).2]; exact ht T₁ T₂
  · exact on_linear supp_empty
  · exact nat_linear X S _ V
  · exact ⟨projective_functionChainComplex_flagged X (char_comp c (Fin.castAdd n')) supp_empty k, proj_tot X (char_comp c (Fin.natAdd n)) le' md' ∅ k, proj_tot X c le md _ k⟩

end ArtinAllFields.EF.Sh.PatchedKunneth.Row
