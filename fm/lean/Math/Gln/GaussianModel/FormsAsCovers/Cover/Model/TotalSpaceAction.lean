import Gln.GaussianModel.FormsAsCovers.Cover.Model.Square
import Gln.GaussianModel.FormsAsCovers.Cover.Model.CompositumAutomorphisms

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period Grand.𝔸 NumberField
open GaussianFoundations.Laurent (OpHom)
open Shtuka (Kbar)
open Joint (detGL)
open RamanujanBound.Cusp (GA)
open Over (Wide Total)
open scoped Grand.Volume
noncomputable section
variable {n : ℕ} [HasField n]

variable (n) in
abbrev Special := Matrix.SpecialLinearGroup (Fin (frank n)) (AdeleRing (𝓞 (Fld n)) (Fld n))

@[simp] theorem detGL_special (g : Special n) : detGL n g.toGL = 1 := by
  rw [Joint.detGL_eq, show Joint.detOne n g.toGL = 1 from (congrArg (Matrix.GeneralLinearGroup.scalar (Fin 1)) (Units.ext g.2 : g.toGL.det = 1)).trans (map_one _), map_one]

theorem absDet_special (g : Special n) : absDet (resGL n g.toGL) = 1 := by rw [← Joint.absDet_detGL, detGL_special, map_one]

def move (g : Special n) : Wide n →+ Wide n := .mk' (fun φ => ((resGL n g.toGL • φ.1.1, φ.1.2), φ.2)) fun _ _ => by simp

variable {L : Lin} [World L] [Arith L] [NeZero n] {𝓖 : Setting L n} {𝓗 : Setting L (base n)} {𝓒 : Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E}

structure Acts (J : Total 𝓖 𝓗 𝓒 f) (σ : Special n → SitedFieldEmbedding J.Ω J.Ω) : Prop where
  one_apply {ι : Type} [Finite ι] (A : J.Ω.Sub ι) : σ 1 A = A
  mul_apply {ι : Type} [Finite ι] (g h) (A : J.Ω.Sub ι) : σ (g * h) A = σ g (σ h A)
  continuous {ι : Type} [Finite ι] (A : J.Ω.Sub ι) : Continuous (σ · A)
  const {ι : Type} [Finite ι] (g) {A : J.Ω.Sub ι} : J.k A → σ g A = A
  left {ι : Type} [Finite ι] (g) (X : Lin.Sub _ ι) : σ g (J.left X) = J.left (Sht.act _ (resGL n g.toGL) X)
  right {ι : Type} [Finite ι] (g) (X : Lin.Sub _ ι) : σ g (J.right X) = J.right X
  third {ι : Type} [Finite ι] (g) (X : Lin.Sub _ ι) : σ g (J.third X) = J.third X
  tail (g M) {Λ} : 0 < Λ → J.counter.tail (image (σ g) M) Λ = J.counter.tail M Λ
  mono (g) {φ a} : J.monos.Mono φ a → J.monos.Mono (move g φ) (OpHom.ofFEmb (σ g) ∘ a)
  numbers (g z) : J.numbers.num (Chow.map (move g) z) = J.numbers.num z

variable (𝓖 𝓗 𝓒) in
def moves (g : Special n) : ∀ j, (Over.factors 𝓖 𝓗 𝓒 j).E →+ (Over.factors 𝓖 𝓗 𝓒 j).E
  | some true => DistribSMul.toAddMonoidHom (Exponent n) (resGL n g.toGL) | some false => .id _ | none => .id _

theorem each_moves (g : Special n) : (each (moves 𝓖 𝓗 𝓒 g)).comp (Over.exponents 𝓖 𝓗 𝓒 f) = (Over.exponents 𝓖 𝓗 𝓒 f).comp (move g) :=
  AddMonoidHom.ext fun φ => funext <| by rintro (_ | _ | _); exacts [rfl, rfl, smul_neg (resGL n g.toGL) φ.1.1]

theorem maps_id (𝓕 : Factor) : 𝓕.Maps 𝓕 (.id _) id := ⟨by simp, (agrees_id 𝓕 _).2⟩

variable {B : Shtuka.Base} {x : B.Point L n} {y : B.Point L (base n)} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  (E : GalExt (intField L) (Kbar L).field Γ) (det : Joint.IsDet x y)

def special : Special n →* symmetries E x y := ((MonoidHom.inl ..).comp Matrix.SpecialLinearGroup.toGL).codRestrict _ (special_mem_symmetries E det)

@[simp] theorem val_special (g) : (special E det g).1 = (g.toGL, 1) := rfl

theorem acts (rank : 2 ≤ frank n) {T : Over.Third 𝓖 𝓒 f x} {h : (host x y).Has (T.compositum 𝓗 y)} (C : h.Count)
    (third : ∀ {ι : Type} [Finite ι] (g) (X : 𝓒.F.Sub ι), act (special E det g) (h.compositum.emb none X) = h.compositum.emb none X) :
    Acts C.total fun g => act (special E det g) := by
  have right {ι : Type} [Finite ι] (g) (X : Lin.Sub _ ι) : act (special E det g) (h.compositum.emb (some false) X) = h.compositum.emb (some false) X :=
    (act_right _ h X).trans (by simp)
  have keeps (g) : Preserves h.compositum (act (special E det g)) (moves 𝓖 𝓗 𝓒 g) := ⟨by rintro _ _ _ ⟨C, -, rfl⟩; exact act_const .., fun _ _ => act_scale .., fun
    | some true => ⟨_, maps_act 𝓖 𝓖 ⟨_, restrictScalarsGL_mem n g.toGL⟩, act_left _ h⟩ | some false => ⟨_, maps_id _, right g⟩ | none => ⟨_, maps_id _, third g⟩⟩
  have num (g) : (C.all.comap (each (moves 𝓖 𝓗 𝓒 g))).num = (1 : ℝ) • C.all.num := by
    obtain ⟨⟨c, eq⟩, b, pos, res⟩ := Compositum.exists_num_map C.𝓢 C.𝓢 (keeps g).maps C.dim C.dim (Nat.mul_pos two_pos (fieldRank_pos n)), C.degree
    replace res z : C.all.num (Chow.map (.single (fun j => (Over.factors 𝓖 𝓗 𝓒 j).E) (some true)) z) = b * 𝓖.numbers.num z := LinearMap.congr_fun res z
    obtain ⟨z, ne⟩ : ∃ z, 𝓖.numbers.num z ≠ 0 := ⟨_, (div_ne_zero_iff.1 (ne_zero_of_eq_one 𝓖.vol_cube)).1⟩
    have : C.all.num ((Chow.map _).comp (Chow.map _) z) = c * C.all.num _ :=
      LinearMap.congr_fun eq (Chow.map (.single (fun j => (Over.factors 𝓖 𝓗 𝓒 j).E) (some true)) z)
    rw [← Chow.map_comp, show (each (moves 𝓖 𝓗 𝓒 g)).comp (.single _ (some true)) = .comp (.single _ (some true)) (moves 𝓖 𝓗 𝓒 g (some true)) from
      AddMonoidHom.ext (each_single _ _), Chow.map_comp, AlgHom.comp_apply, res, res, moves, 𝓖.num_map rank (restrictScalarsGL_mem ..), mul_left_comm, absDet_special, one_pow] at this
    rwa [mul_right_cancel₀ (mul_ne_zero pos.ne' ne) this]
  have scales (g) := (keeps g).scales C.𝓢 C.dim one_pos (num g)
  have tail (g M Λ) (l : 0 < Λ) := Scales.tail_eq (σ := act (special E det g⁻¹)) (fun A => by simp [← act_mul]) (scales g) (by rw [inv_one]; exact scales g⁻¹) M l
  refine ⟨fun A => by rw [map_one]; exact act_one A, fun _ _ A => by rw [map_mul]; exact act_mul .., fun A => (continuous_act A).comp
    ((Matrix.SpecialLinearGroup.continuous_toGL.prodMk continuous_const).subtype_mk _), (keeps · |>.const), fun _ => act_left _ h, right, third,
    fun g M Λ l => by simpa only [one_mul] using tail g M Λ l, fun g φ a m => ?_, fun g z => ?_⟩
  · have := (keeps g).mono C.𝓢 (τ := act (special E det g⁻¹)) (fun A => by simp [← act_mul]) one_pos (tail g) m
    rwa [← AddMonoidHom.comp_apply, each_moves] at this
  · change C.all.num ((Chow.map _).comp (Chow.map _) z) = _
    rw [← Chow.map_comp, ← each_moves, Chow.map_comp]
    exact (LinearMap.congr_fun (num g) _).trans (one_mul _)

variable (𝓖 𝓗) {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two} {u : (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass F.Sq}

variable {𝓖 𝓗 𝓜} in
structure Lifts {U cauchy} (J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..)) (g : GA (frank n) (Fld n)) (γ : PartialFieldEmb (intClosure L) L)
    (σ : SitedFieldEmbedding J.Ω J.Ω) : Prop where
  galois {ι : Type} [Finite ι] {X : L.Sub ι} : (intClosure L X → intClosure L (γ X)) ∧ (intField L X → γ X = X)
  onto {ι : Type} [Finite ι] (A : J.Ω.Sub ι) : ∃ A', σ A' = A
  left {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : σ (J.left X) = J.left (Sht.act _ (resGL n g) X)
  right {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : σ (J.right X) = J.right (Sht.act _ (detGL n g) X)
  leg₁ {ι : Type} [Finite ι] (X : F.lin.Sub ι) : σ (J.third (F.leg₁ X)) = J.third (F.leg₁ X)
  leg₂ {ι : Type} [Finite ι] {X Y : F.lin.Sub ι} : F.incl Y = frob L (absDet (resGL n g)).log (γ (F.incl X)) → σ (J.third (F.leg₂ X)) = J.third (F.leg₂ Y)

variable {𝓖 𝓗 𝓜} in
structure IsAdelic {U cauchy} (J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..)) : Prop where
  legs ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι) : legField L n (F.incl X) →
    J.left (Sht.leg₁ L n (F.incl X)) = J.third (F.leg₁ X) ∧ J.left (Sht.leg₂ L n (F.incl X)) = J.third (F.leg₂ X)
  acts : ∃ σ, Acts J σ
  lifts (g) : ∃ γ σ, Lifts J g γ σ

theorem exists_count [Subsingleton (InfinitePlace (Fld n))] (rank : 2 ≤ frank n) (two : Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb F.incl (𝓣.x i))
    (U cauchy) : ∃ (B : _) (x : Shtuka.Base.Point L n B) (y : _) (C : (has 𝓖 𝓗 𝓜 two (u := u) x y U cauchy).Count), IsAdelic C.total := by
  obtain ⟨B, x, y, a, b, det⟩ := exists_rational L n
  obtain ⟨Γ, _, _, _, _, _, ⟨E⟩⟩ : IsGaloisExt (intField L) (Kbar L).field := (closedFlow L).isClosure.1
  have h := has 𝓖 𝓗 𝓜 two x y U cauchy
  obtain ⟨C⟩ : Nonempty h.Count := inferInstance
  refine ⟨B, x, y, C, fun _ _ X m => (Over.toField_legs x m).imp (h.same (some true) none) (h.same (some true) none), ⟨_, acts E det rank C fun g => ?_⟩, fun g => ?_⟩
  · refine CoverField.ext_legs ((act (special E det g)).comp (h.compositum.emb none)) _ (fun _ _ _ => act_leg₁ _ (h.incl_emb none) rfl)
      fun _ _ X => act_leg₂ _ (h.incl_emb none) ?_
    rw [val_special, absDet_special, Real.log_one, Prod.snd_one, inv_one, E.one_apply (F.closure_incl X)]
    exact ((closedFlow L).zero (F.closure_incl X)).symm
  obtain ⟨γ, m⟩ := exists_fixing E a b det g
  exact ⟨E γ⁻¹, act ⟨_, m⟩, ⟨E.mem _, E.fixes _⟩, fun A => ⟨act (⟨_, m⟩ : symmetries E x y)⁻¹ A, (act_mul ..).symm.trans (by rw [mul_inv_cancel, act_one])⟩, act_left _ h,
    act_right _ h, fun _ => act_leg₁ _ (h.incl_emb none) rfl, act_leg₂ ⟨_, m⟩ (h.incl_emb none)⟩

end
end FormsAsCovers.Cover.Model
