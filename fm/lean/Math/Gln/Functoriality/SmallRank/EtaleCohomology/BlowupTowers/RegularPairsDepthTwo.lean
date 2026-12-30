import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.CountingDivisibility
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.ProetalePresentation
section
noncomputable section
namespace EtaleDuality
namespace RegularPairsFlatBaseChange
open RingTheory.Sequence Pointwise

theorem reg_iff {A : Type} [CommRing A] (a b : A) :
    IsSMulRegular (A ⧸ Ideal.span {a}) b ↔ ∀ x, b * x ∈ Ideal.span {a} → x ∈ Ideal.span {a} :=
  isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.span {a}) b

theorem reg_pair {A : Type} [CommRing A] {a b : A} (h : IsSMulRegular (A ⧸ Ideal.span {a}) b)
    (x y : A) (e : b * x = a * y) : ∃ z, x = a * z := by
  have := (reg_iff a b).1 h x (e ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 this
  exact ⟨z, by rw [← hz, mul_comm]⟩

theorem reg_pow_one {A : Type} [CommRing A] {a b : A}
    (h : ∀ x y : A, b * x = a * y → ∃ z, x = a * z) (m : ℕ) :
    ∀ x y : A, b ^ m * x = a * y → ∃ z, x = a * z := by
  induction m with
  | zero => intro x y e; exact ⟨y, by simpa using e⟩
  | succ m ih =>
    intro x y e
    obtain ⟨z, hz⟩ := h (b ^ m * x) y (by rw [← e]; ring)
    exact ih x z hz

theorem reg_pow {A : Type} [CommRing A] {a b : A} (ha : ∀ x : A, a * x = 0 → x = 0)
    (h : ∀ x y : A, b * x = a * y → ∃ z, x = a * z) (m n : ℕ) :
    ∀ x y : A, b ^ m * x = a ^ n * y → ∃ z, x = a ^ n * z := by
  induction n with
  | zero => intro x _ _; exact ⟨x, by simp⟩
  | succ n ih =>
    intro x y e
    obtain ⟨w, rfl⟩ := reg_pow_one h m x (a ^ n * y) (by rw [e]; ring)
    have e' : b ^ m * w = a ^ n * y := by
      have : a * (b ^ m * w - a ^ n * y) = 0 := by
        have : a * (b ^ m * w - a ^ n * y) = b ^ m * (a * w) - a ^ (n + 1) * y := by ring
        rw [this, e, sub_self]
      exact sub_eq_zero.1 (ha _ this)
    obtain ⟨z, rfl⟩ := ih w y e'
    exact ⟨z, by ring⟩

theorem glue {A S₁ S₂ S₃ : Type} [CommRing A] [CommRing S₁] [CommRing S₂] [CommRing S₃]
    [Algebra A S₁] [Algebra A S₂] [Algebra A S₃] {a b : A} (ha : ∀ x : A, a * x = 0 → x = 0)
    (h : ∀ x y : A, b * x = a * y → ∃ z, x = a * z)
    [IsLocalization.Away a S₁] [IsLocalization.Away b S₂] [IsLocalization.Away (a * b) S₃]
    (l₁ : S₁ →+* S₃) (l₂ : S₂ →+* S₃) (c₁ : ∀ r, l₁ (algebraMap A S₁ r) = algebraMap A S₃ r)
    (c₂ : ∀ r, l₂ (algebraMap A S₂ r) = algebraMap A S₃ r) (e₁ : S₁) (e₂ : S₂) (e : l₁ e₁ = l₂ e₂) :
    ∃ r : A, algebraMap A S₁ r = e₁ ∧ algebraMap A S₂ r = e₂ := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj a e₁
  obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj b e₂
  have hx' := congrArg l₁ hx
  have hy' := congrArg l₂ hy
  simp only [map_mul, map_pow, c₁, c₂] at hx' hy'
  have e3 : algebraMap A S₃ (x * b ^ m) = algebraMap A S₃ (y * a ^ n) := by
    simp only [map_mul, map_pow]
    rw [← hx', ← hy', e]; ring
  obtain ⟨⟨_, k, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (a * b)) S₃).1 e3
  simp only at hc
  have hc' : b ^ (k + m) * x = a ^ n * (y * b ^ k) := by
    have : a ^ k * (b ^ (k + m) * x - a ^ n * (y * b ^ k)) = 0 := by
      have : a ^ k * (b ^ (k + m) * x - a ^ n * (y * b ^ k))
          = (a * b) ^ k * (x * b ^ m) - (a * b) ^ k * (y * a ^ n) := by ring
      rw [this, hc, sub_self]
    have ha' : ∀ (k : ℕ) (t : A), a ^ k * t = 0 → t = 0 := by
      intro k
      induction k with
      | zero => intro t e; simpa using e
      | succ k ih => intro t e; exact ih t (ha _ (by rw [← e]; ring))
    exact sub_eq_zero.1 (ha' k _ this)
  obtain ⟨r, rfl⟩ := reg_pow ha h (k + m) n x _ hc'
  have u₁ : IsUnit (algebraMap A S₁ a) := IsLocalization.Away.algebraMap_isUnit a
  have u₂ : IsUnit (algebraMap A S₂ b) := IsLocalization.Away.algebraMap_isUnit b
  have ha' : ∀ (k : ℕ) (t : A), a ^ k * t = 0 → t = 0 := by
    intro k
    induction k with
    | zero => intro t e; simpa using e
    | succ k ih => intro t e; exact ih t (ha _ (by rw [← e]; ring))
  have hd : b ^ (k + m) * r = y * b ^ k := by
    refine sub_eq_zero.1 (ha' n _ ?_)
    have : a ^ n * (b ^ (k + m) * r - y * b ^ k)
        = b ^ (k + m) * (a ^ n * r) - a ^ n * (y * b ^ k) := by ring
    rw [this, hc', sub_self]
  refine ⟨r, ?_, ?_⟩
  · apply (u₁.pow n).mul_left_cancel
    rw [map_mul, map_pow] at hx
    rw [mul_comm _ e₁, hx]
  · apply (u₂.pow (k + m)).mul_left_cancel
    have hd' := congrArg (algebraMap A S₂) hd
    simp only [map_mul, map_pow] at hd'
    rw [hd', ← hy, pow_add]; ring

theorem quot_iff {A : Type} [CommRing A] (a b : A) :
    IsSMulRegular (QuotSMulTop a A) b ↔ IsSMulRegular (A ⧸ Ideal.span {a}) b := by
  have hm : ∀ x : A, x ∈ (a • ⊤ : Submodule A A) ↔ x ∈ Ideal.span {a} := by
    intro x
    rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, -, rfl⟩; exact ⟨y, by simp [mul_comm]⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, trivial, by simp [mul_comm]⟩
  rw [reg_iff]
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem (a • ⊤ : Submodule A A) b).trans ?_
  simp only [hm, smul_eq_mul]

theorem reg_base {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Module.Flat A R] (a₁ a₂ : A)
    (h₁ : IsSMulRegular A a₁) (h₂ : IsSMulRegular (A ⧸ Ideal.span {a₁}) a₂) :
    IsSMulRegular R (algebraMap A R a₁) ∧
      IsSMulRegular (R ⧸ Ideal.span {algebraMap A R a₁}) (algebraMap A R a₂) := by
  have hw : IsWeaklyRegular A [a₁, a₂] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff]
    exact ⟨h₁, (quot_iff a₁ a₂).2 h₂, IsWeaklyRegular.nil _ _⟩
  have hr : IsWeaklyRegular R [algebraMap A R a₁, algebraMap A R a₂] := IsWeaklyRegular.of_flat hw
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff] at hr
  exact ⟨hr.1, (quot_iff _ _).1 hr.2.1⟩

theorem flat_of_system {B O ι : Type} [CommRing B] [CommRing O] (ψ : B →+* O) [Nonempty ι]
    (S : ι → Type) [∀ i, CommRing (S i)] (g : ∀ i, B →+* S i) (h : ∀ i, S i →+* O)
    (hf : ∀ i, (g i).Flat) (hc : ∀ i, (h i).comp (g i) = ψ)
    (hd : ∀ i j, ∃ (k : ι) (u : S i →+* S k) (v : S j →+* S k), u.comp (g i) = g k ∧ v.comp (g j) = g k ∧
      (h k).comp u = h i ∧ (h k).comp v = h j)
    (hs : ∀ y, ∃ i z, h i z = y)
    (hk : ∀ i z, h i z = 0 → ∃ (k : ι) (u : S i →+* S k), u.comp (g i) = g k ∧ (h k).comp u = h i ∧ u z = 0) :
    ψ.Flat := by
  have lift : ∀ (l : ℕ) (x : Fin l → O), ∃ (i : ι) (z : Fin l → S i), ∀ j, h i (z j) = x j := by
    intro l
    induction l with
    | zero => intro x; exact ⟨Classical.arbitrary ι, fun j => j.elim0, fun j => j.elim0⟩
    | succ l ih =>
      intro x
      obtain ⟨i, z, hz⟩ := ih (fun j => x j.succ)
      obtain ⟨i', z', hz'⟩ := hs (x 0)
      obtain ⟨k, u, v, -, -, hu, hv⟩ := hd i i'
      refine ⟨k, Fin.cons (v z') (fun j => u (z j)), fun j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]; rw [← hz', ← hv]; rfl
      · simp only [Fin.cons_succ]; rw [← hz j, ← hu]; rfl
  algebraize [ψ]
  change Module.Flat B O
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l f x e
  obtain ⟨i, z, hz⟩ := lift l x
  have e0 : h i (∑ j, g i (f j) * z j) = 0 := by
    rw [map_sum]
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hz, Algebra.smul_def]
    change _ = ψ (f j) * _
    rw [← hc i]; rfl
  obtain ⟨k, u, hu, hu', hu0⟩ := hk i _ e0
  have hfl := hf k
  algebraize [g k]
  have := (Module.Flat.iff_forall_isTrivialRelation (R := B) (M := S k)).1 hfl
    (f := f) (x := fun j => u (z j)) (by
      rw [map_sum] at hu0
      rw [← hu0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Algebra.smul_def]
      change g k (f j) * _ = _
      rw [← hu]; rfl)
  obtain ⟨m, c, y, h1, h2⟩ := this
  refine ⟨m, c, fun t => h k (y t), fun j => ?_, h2⟩
  have := congrArg (h k) (h1 j)
  rw [← hz j, ← hu', RingHom.comp_apply, this, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change h k (g k (c j t)) * _ = ψ (c j t) * _
  rw [← hc k]; rfl

end RegularPairsFlatBaseChange
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleDuality
namespace PuncturedIdempotentRestriction

variable {X : Scheme.{0}}

abbrev restr {U V : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) := (X.presheaf.map (homOfLE h).op).hom

theorem restr_restr {U V T : X.Opens} (h₁ : U ≤ V) (h₂ : V ≤ T) (s : Γ(X, T)) :
    restr h₁ (restr h₂ s) = restr (h₁.trans h₂) s := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op).hom s = _
  rw [← Functor.map_comp]
  rfl

theorem sep_zero [IsAffine X] (a : Γ(X, ⊤)) (ha : ∀ x : Γ(X, ⊤), a * x = 0 → x = 0) {W : X.Opens}
    (hD : X.basicOpen a ≤ W) (s : Γ(X, W)) (hs : restr hD s = 0) : s = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf W s 0 fun x hx => ?_
  obtain ⟨f, hf, hxf⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := W) ⟨x, hx⟩ trivial
  have ht : restr hf s = 0 := by
    have hU : IsAffineOpen (X.basicOpen f) := (isAffineOpen_top X).basicOpen f
    let a' : Γ(X, X.basicOpen f) := algebraMap Γ(X, ⊤) Γ(X, X.basicOpen f) a
    have hreg : IsSMulRegular Γ(X, ⊤) a := fun x y e => by
      have : a * (x - y) = 0 := by
        have e' : a * x = a * y := e
        rw [mul_sub, e', sub_self]
      exact sub_eq_zero.1 (ha _ this)
    have hreg' : IsSMulRegular Γ(X, X.basicOpen f) a' :=
      hreg.of_isLocalization Γ(X, X.basicOpen f) (Submonoid.powers f)
    have hL := hU.isLocalization_basicOpen a'
    have hle : X.basicOpen a' ≤ X.basicOpen a :=
      (Scheme.basicOpen_res X a (homOfLE (X.basicOpen_le f)).op).trans_le inf_le_right
    have hle' : X.basicOpen a' ≤ X.basicOpen f := X.basicOpen_le a'
    have h0 : algebraMap Γ(X, X.basicOpen f) Γ(X, X.basicOpen a') (restr hf s) = 0 := by
      change restr hle' (restr hf s) = 0
      rw [restr_restr, ← restr_restr hle hD, hs, map_zero]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a') _ _).1 h0
    have hp : ∀ (n : ℕ) (t : Γ(X, X.basicOpen f)), a' ^ n * t = 0 → t = 0 := by
      intro n
      induction n with
      | zero => intro t e; simpa using e
      | succ n ih =>
        intro t e
        refine ih t (hreg' ?_)
        change a' * _ = a' * 0
        rw [mul_zero, ← e]; ring
    exact hp n _ hn
  have e1 := X.presheaf.germ_res_apply (homOfLE hf) x hxf s
  have e2 := X.presheaf.germ_res_apply (homOfLE hf) x hxf 0
  refine e1.symm.trans (Eq.trans ?_ e2)
  exact congrArg _ (ht.trans (map_zero _).symm)

theorem idem [IsAffine X] (a b : Γ(X, ⊤)) (ha : ∀ x : Γ(X, ⊤), a * x = 0 → x = 0)
    (h : ∀ x y : Γ(X, ⊤), b * x = a * y → ∃ z, x = a * z)
    (hid : ∀ r : Γ(X, ⊤), r * r = r → r = 0 ∨ r = 1) {W : X.Opens}
    (h₁ : X.basicOpen a ≤ W) (h₂ : X.basicOpen b ≤ W) (e : Γ(X, W)) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  have k₁ : X.basicOpen (a * b) ≤ X.basicOpen a := by rw [Scheme.basicOpen_mul]; exact inf_le_left
  have k₂ : X.basicOpen (a * b) ≤ X.basicOpen b := by rw [Scheme.basicOpen_mul]; exact inf_le_right
  obtain ⟨r, hr₁, -⟩ := RegularPairsFlatBaseChange.glue (S₁ := Γ(X, X.basicOpen a)) (S₂ := Γ(X, X.basicOpen b))
    (S₃ := Γ(X, X.basicOpen (a * b))) ha h (restr k₁) (restr k₂)
    (fun r => restr_restr k₁ (X.basicOpen_le a) r) (fun r => restr_restr k₂ (X.basicOpen_le b) r)
    (restr h₁ e) (restr h₂ e) (by rw [restr_restr, restr_restr])
  have hr₁' : restr (X.basicOpen_le a) r = restr h₁ e := hr₁
  have hrr : r * r = r := by
    refine sub_eq_zero.1 (sep_zero a ha (X.basicOpen_le a) _ ?_)
    rw [map_sub, map_mul, hr₁', ← map_mul, he, sub_self]
  have hW : W ≤ ⊤ := le_top
  have heq : e = restr hW r := by
    refine sub_eq_zero.1 (sep_zero a ha h₁ _ ?_)
    rw [map_sub, restr_restr, hr₁', sub_self]
  rcases hid r hrr with rfl | rfl
  · left; rw [heq, map_zero]
  · right; rw [heq, map_one]

end PuncturedIdempotentRestriction
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ProEtaleFlatness

theorem flat_of_etale {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (h : f.Etale) : f.Flat := by
  algebraize [f]
  change Module.Flat A B
  infer_instance

theorem flat_proEt {B O : Type} [CommRing B] [CommRing O] (ψ : B →+* O) (hp : IsProEt (specMapOfRingHom₂ ψ)) : ψ.Flat := by
  obtain ⟨I, _, _, F, π, ⟨hl⟩, hF⟩ := hp
  let D := F ⋙ Over.forget (Sp B)
  let c := (Over.forget (Sp B)).mapCone (Cone.mk _ π)
  have hc : IsLimit c := isLimitOfPreserves (Over.forget (Sp B)) hl
  have hA : ∀ i, IsAffine (D.obj i) := fun i => by
    exact @isAffine_of_isAffineHom _ _ (F.obj i).hom (hF i).2 _
  let g : ∀ i, B →+* Γ(D.obj i, ⊤) := fun i =>
    (F.obj i).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  let h : ∀ i, Γ(D.obj i, ⊤) →+* O := fun i =>
    (Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom.comp (π.app i).left.appTop.hom
  have hcomp : ∀ i, (h i).comp (g i) = ψ := fun i => by
    ext b
    have hw : (π.app i).left ≫ (F.obj i).hom = specMapOfRingHom₂ ψ := Over.w (π.app i)
    rw [← appTop_spm_apply ψ b, ← hw, Scheme.Hom.comp_appTop]
    rfl
  have hflat : ∀ i, (g i).Flat := fun i => by
    have : IsAffine (F.obj i).left := hA i
    have he : (g i).Etale := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective
      (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv.bijective)
      (HasRingHomProperty.appTop (P := @Etale) _ (hF i).1)
    exact flat_of_etale he
  let t : ∀ {i k : I}, (k ⟶ i) → (Γ(D.obj i, ⊤) →+* Γ(D.obj k, ⊤)) := fun f => (F.map f).left.appTop.hom
  have ht₁ : ∀ {i k : I} (f : k ⟶ i), (t f).comp (g i) = g k := by
    intro i k f
    have hw : (F.map f).left ≫ (F.obj i).hom = (F.obj k).hom := Over.w (F.map f)
    have hw' : (F.obj k).hom.appTop = (F.obj i).hom.appTop ≫ (F.map f).left.appTop := by
      rw [← hw, Scheme.Hom.comp_appTop]
    ext b
    exact (congrArg (fun φ : Γ(Sp B, ⊤) ⟶ Γ((F.obj k).left, ⊤) =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)) hw').symm
  have ht₂ : ∀ {i k : I} (f : k ⟶ i), (h k).comp (t f) = h i := by
    intro i k f
    have hw : (π.app k).left ≫ (F.map f).left = (π.app i).left :=
      congrArg (fun φ => CommaMorphism.left φ) ((Cone.mk _ π).w f)
    have hw' : (π.app i).left.appTop = (F.map f).left.appTop ≫ (π.app k).left.appTop := by
      rw [← hw, Scheme.Hom.comp_appTop]
    ext y
    exact congrArg (fun φ : Γ(D.obj i, ⊤) ⟶ Γ(Sp O, ⊤) =>
      (Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom (φ.hom y)) hw'.symm
  have : Nonempty I := IsCofiltered.nonempty
  refine RegularPairsFlatBaseChange.flat_of_system ψ (fun i => Γ(D.obj i, ⊤)) g h hflat hcomp (fun i j => ?_) (fun y => ?_)
    (fun i z hz => ?_)
  · exact ⟨IsCofiltered.min i j, t (IsCofiltered.minToLeft i j), t (IsCofiltered.minToRight i j),
      ht₁ _, ht₁ _, ht₂ _, ht₂ _⟩
  · obtain ⟨i, s, hs⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit D c hc
      ((Scheme.ΓSpecIso (CommRingCat.of O)).inv y)
    refine ⟨i, s, ?_⟩
    change (Scheme.ΓSpecIso (CommRingCat.of O)).hom ((c.π.app i).appTop s) = y
    rw [hs]
    simp
  · have hs : (c.π.app i).appTop z = 0 := by
      apply (Scheme.ΓSpecIso (CommRingCat.of O)).commRingCatIsoToRingEquiv.injective
      refine hz.trans ?_
      exact (map_zero _).symm
    obtain ⟨j, f, hj⟩ := exists_appTop_map_eq_zero_of_isAffine_of_isLimit D c hc i z hs
    exact ⟨j, t f, ht₁ f, ht₂ f, hj⟩

end ProEtaleFlatness
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace DepthTwoPuncturedConnected

theorem local_idem {R : Type} [CommRing R] [IsLocalRing R] (r : R) (h : r * r = r) : r = 0 ∨ r = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with u | u
  · right
    exact u.mul_left_cancel (by rw [h, mul_one])
  · left
    refine u.mul_left_cancel ?_
    rw [mul_zero, sub_mul, one_mul, h, sub_self]

theorem punctured {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) (a₁ a₂ : R) (m₁ : a₁ ∈ I) (m₂ : a₂ ∈ I)
    (h₁ : IsSMulRegular R a₁) (h₂ : IsSMulRegular (R ⧸ Ideal.span {a₁}) a₂) (W : (Sp R).Opens)
    (hW : (W : Set (Sp R)) = (PrimeSpectrum.zeroLocus (I : Set R))ᶜ) (e : Γ(Sp R, W)) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  let φ : CommRingCat.of R ≃+* Γ(Sp R, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have hb : ∀ a ∈ I, (Sp R).basicOpen (φ a) ≤ W := by
    intro a ha p hp
    have hp' : p ∈ (PrimeSpectrum.basicOpen a : (Sp R).Opens) := by
      rw [← basicOpen_eq_of_affine (R := CommRingCat.of R) a]
      exact hp
    have : p ∈ (W : Set (Sp R)) := by
      rw [hW]
      intro hz
      exact hp' (hz ha)
    exact this
  refine PuncturedIdempotentRestriction.idem (φ a₁) (φ a₂) (fun x e0 => ?_) (fun x y e0 => ?_) (fun r hr => ?_) (hb _ m₁) (hb _ m₂) e he
  · obtain ⟨y, rfl⟩ := φ.surjective x
    rw [← map_mul, map_eq_zero_iff φ φ.injective] at e0
    have : y = 0 := h₁ (by
      change a₁ * y = a₁ * 0
      rw [e0, mul_zero])
    rw [this, map_zero]
  · obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [← map_mul, ← map_mul] at e0
    obtain ⟨z, rfl⟩ := RegularPairsFlatBaseChange.reg_pair h₂ x y (φ.injective e0)
    exact ⟨φ z, map_mul φ _ _⟩
  · obtain ⟨r, rfl⟩ := φ.surjective r
    rw [← map_mul] at hr
    rcases local_idem (R := R) r (φ.injective hr) with h | h
    · left; rw [h]; exact map_zero φ
    · right; rw [h]; exact map_one φ

end DepthTwoPuncturedConnected

theorem stDepth : StDepth :=
  ⟨fun _ _ _ I a₁ a₂ m₁ m₂ h₁ h₂ W hW e he => DepthTwoPuncturedConnected.punctured I a₁ a₂ m₁ m₂ h₁ h₂ W hW e he,
    fun _ _ _ _ s h => ProEtaleFlatness.flat_proEt s h,
    fun _ _ _ _ _ _ a₁ a₂ h₁ h₂ => RegularPairsFlatBaseChange.reg_base a₁ a₂ h₁ h₂⟩

end EtaleDuality
end
end
