import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative

namespace SemilinearAction₂

theorem spec_eq {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {g : S →+* T} {h : R →+* T}
    (e : ∀ x, g (f x) = h x) : spec g ≫ spec f = spec h :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm.trans (congrArg spec (RingHom.ext e : g.comp f = h))

theorem spec_sq {R S S' T : Type} [CommRing R] [CommRing S] [CommRing S'] [CommRing T] {f : R →+* S} {g : S →+* T} {f' : R →+* S'}
    {g' : S' →+* T} (e : ∀ x, g (f x) = g' (f' x)) : spec g ≫ spec f = spec g' ≫ spec f' :=
  (spec_eq (h := g'.comp f') e).trans (spec_eq fun _ => rfl).symm

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem value_comp {X Y : Scheme.{0}} {x : Spec (.of F) ⟶ X} {V : Pl κ F} {y : Spec (.of κ) ⟶ X} (h : Value x V y) (p : X ⟶ Y) :
    Value (x ≫ p) V (y ≫ p) := by
  obtain ⟨z, ev, h₁, rfl, rfl⟩ := h
  exact ⟨z ≫ p, ev, h₁, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm⟩

theorem deg_map (r : Pl κ F → Pl κ F) (D : Div κ F) : deg (D.mapDomain r) = deg D :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

def Moves (t : RingAut F) (r : Pl κ F → Pl κ F) : Prop := ∀ W, (r W).1 = W.1.comap t.symm.toRingHom

theorem Moves.unique {t u : RingAut F} {r m : Pl κ F → Pl κ F} (h : Moves t r) (h' : Moves u m) (e : t = u) : r = m := by
  subst e
  exact funext fun W => Subtype.ext ((h W).trans (h' W).symm)

theorem Moves.one : Moves (1 : RingAut F) (id : Pl κ F → Pl κ F) := fun _ => rfl

theorem Moves.mul {t u : RingAut F} {r m : Pl κ F → Pl κ F} (h : Moves t r) (h' : Moves u m) : Moves (t * u) (r ∘ m) := fun W => by
  rw [Function.comp, h, h']
  rfl

variable {K L : Type} [Field K] [Field L] [Algebra K κ] {J : Finset F}

theorem lifts_one : Lifts J (1 : Gal(κ/K)) 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem lifts_mul {σ θ : Gal(κ/K)} {t u : RingAut F} (h : Lifts J σ t) (h' : Lifts J θ u) : Lifts J (σ * θ) (t * u) :=
  ⟨fun c => (congrArg t (h'.1 c)).trans (h.1 _), fun z hz => (congrArg t (h'.2 z hz)).trans (h.2 z hz)⟩

theorem lifts_inv {σ : Gal(κ/K)} {t : RingAut F} (h : Lifts J σ t) : Lifts J σ⁻¹ t⁻¹ :=
  ⟨fun c => t.symm_apply_eq.2 ((h.1 _).trans (congrArg _ (σ.apply_symm_apply c))).symm, fun z hz => t.symm_apply_eq.2 (h.2 z hz).symm⟩

theorem exists_moves {σ : Gal(κ/K)} {t : RingAut F} (h : Lifts J σ t) : ∃ r : Pl κ F → Pl κ F, Moves t r := by
  refine ⟨fun W => ⟨W.1.comap t.symm.toRingHom, fun c => ?_, fun e => W.2.2 (eq_top_iff.2 fun z _ => ?_)⟩, fun _ => rfl⟩
  · change t⁻¹ (algebraMap κ F c) ∈ W.1
    rw [(lifts_inv h).1]
    exact W.2.1 _
  · have : t z ∈ W.1.comap t.symm.toRingHom := e.ge (ValuationSubring.mem_top _)
    have : t.symm (t z) ∈ W.1 := this
    rwa [t.symm_apply_apply] at this

variable [Algebra K F] [IsScalarTower K κ F] [Algebra L κ] [Algebra L F] [IsScalarTower L κ F]

section base
variable {f : K →+* L} {A : AbelianVariety K} {B : AbelianVariety L} {pr : B.X.left ⟶ A.X.left}

theorem points (h : IsBaseChange f A.X B.X pr) (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω]
    (hf : ∀ c, algebraMap L Ω (f c) = algebraMap K Ω c) :
    ∃ e : (specOver L Ω ⟶ B.X) ≃* (specOver K Ω ⟶ A.X), ∀ y, (e y).left = y.left ≫ pr :=
  h.points (specOver L Ω) (spec (algebraMap K Ω)) (spec_eq hf).symm

theorem tower (hf : ∀ c, algebraMap L κ (f c) = algebraMap K κ c) (c : K) : algebraMap L F (f c) = algebraMap K F c := by
  rw [IsScalarTower.algebraMap_apply L κ F, hf, ← IsScalarTower.algebraMap_apply]

theorem down (h : IsBaseChange f A.X B.X pr) (hf : ∀ c, algebraMap L κ (f c) = algebraMap K κ c) {x' : specOver L F ⟶ B.X}
    {s' : DivHom κ F B} (j : IsJacobian x' s') :
    ∃ (x : specOver K F ⟶ A.X) (s : DivHom κ F A), IsJacobian x s ∧ ∀ D, (s D).left = (s' D).left ≫ pr := by
  obtain ⟨e, he⟩ := points h κ hf
  obtain ⟨E, hE⟩ := points h F (tower hf)
  refine ⟨E x', e.toMonoidHom.comp s', ⟨fun V => ?_, fun y => ?_, fun D hD => ?_⟩, fun D => he _⟩
  · have := value_comp (j.sum V) pr
    exact (congrArg₂ (Value · V ·) (hE x') (he _)).mpr this
  · obtain ⟨D, hD, e'⟩ := j.onto (e.symm y)
    exact ⟨D, hD, (congrArg e e').trans (e.apply_symm_apply y)⟩
  · exact e.map_eq_one_iff.trans (j.ker D hD)

theorem up [CharZero κ] [IsAlgClosed κ] (hv : StValue) (hF : Fn κ F) (h : IsBaseChange f A.X B.X pr)
    (hf : ∀ c, algebraMap L κ (f c) = algebraMap K κ c) {x : specOver K F ⟶ A.X} {s : DivHom κ F A} (j : IsJacobian x s) :
    ∃ (x' : specOver L F ⟶ B.X) (s' : DivHom κ F B), IsJacobian x' s' ∧ ∀ D, (s D).left = (s' D).left ≫ pr := by
  obtain ⟨e, he⟩ := points h κ hf
  obtain ⟨E, hE⟩ := points h F (tower hf)
  obtain ⟨x', rfl⟩ := E.surjective x
  obtain ⟨s', hs', -⟩ := hv.sum κ F hF L B x'
  obtain rfl : s = e.toMonoidHom.comp s' := (hv.sum κ F hF K A (E x')).unique j.sum fun V =>
    (congrArg₂ (Value · V ·) (hE x') (he _)).mpr (value_comp (hs' V) pr)
  refine ⟨x', s', ⟨hs', fun y => ?_, fun D hD => ?_⟩, fun D => he _⟩
  · obtain ⟨D, hD, e'⟩ := j.onto (e y)
    exact ⟨D, hD, e.injective e'⟩
  · exact e.map_eq_one_iff.symm.trans (j.ker D hD)
end base

variable [Algebra K L] [IsScalarTower K L κ] {A : AbelianVariety L} {x : specOver L F ⟶ A.X} {s : DivHom κ F A}

def Above (σ : Gal(κ/K)) (τ : Gal(L/K)) : Prop := ∀ c, σ (algebraMap L κ c) = algebraMap L κ (τ c)

omit [IsScalarTower K L κ] in
theorem Above.mul {σ σ' : Gal(κ/K)} {τ τ' : Gal(L/K)} (h : Above σ τ) (h' : Above σ' τ') : Above (σ * σ') (τ * τ') :=
  fun c => (congrArg σ (h' c)).trans (h _)

omit [IsScalarTower K L κ] in
theorem Above.inv {σ : Gal(κ/K)} {τ : Gal(L/K)} (h : Above σ τ) : Above σ⁻¹ τ⁻¹ :=
  fun c => σ.symm_apply_eq.2 ((h _).trans (congrArg _ (τ.apply_symm_apply c))).symm

def Acts (J : Finset F) (s : DivHom κ F A) (τ : Gal(L/K)) (ρ : A.X.left ⟶ A.X.left) : Prop :=
  ∀ (σ : Gal(κ/K)) (t : RingAut F) (r : Pl κ F → Pl κ F), Above σ τ → Lifts J σ t → Moves t r → ∀ D, deg D = 0 →
    (s (ofAdd (D.mapDomain r))).left ≫ ρ = spec (σ : κ →+* κ) ≫ (s (ofAdd D)).left

omit [Algebra K F] [IsScalarTower K κ F] [Algebra L F] [IsScalarTower L κ F] [IsScalarTower K L κ] in
theorem acts_one (hc : ∀ θ, Commutes J s θ) : Acts J s (1 : Gal(L/K)) (𝟙 _) := fun σ t r a l m D hD =>
  (Category.comp_id _).trans (congrArg (·.left) (hc (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) a) t r l m D hD))

omit [Algebra K F] [IsScalarTower K κ F] [Algebra L F] [IsScalarTower L κ F] [IsScalarTower K L κ] in
theorem acts_mul {τ τ' : Gal(L/K)} {ρ ρ' : A.X.left ⟶ A.X.left} {σ : Gal(κ/K)} {t : RingAut F} {r : Pl κ F → Pl κ F} (a : Above σ τ)
    (l : Lifts J σ t) (m : Moves t r)
    (h : ∀ D, deg D = 0 → (s (ofAdd (D.mapDomain r))).left ≫ ρ = spec (σ : κ →+* κ) ≫ (s (ofAdd D)).left) (h' : Acts J s τ' ρ') :
    Acts J s (τ * τ') (ρ ≫ ρ') := by
  intro σ₁ t₁ r₁ a₁ l₁ m₁ D hD
  have a₂ := a.inv.mul a₁
  rw [inv_mul_cancel_left] at a₂
  have l₂ := lifts_mul (lifts_inv l) l₁
  obtain ⟨r₂, m₂⟩ := exists_moves l₂
  obtain rfl : r₁ = r ∘ r₂ := m₁.unique (m.mul m₂) (mul_inv_cancel_left _ _).symm
  have e₁ := h (D.mapDomain r₂) ((deg_map _ _).trans hD)
  have e₂ := h' _ _ _ a₂ l₂ m₂ D hD
  have e₃ : spec (σ : κ →+* κ) ≫ spec ((σ⁻¹ * σ₁ : Gal(κ/K)) : κ →+* κ) = spec (σ₁ : κ →+* κ) := spec_eq fun c => σ.apply_symm_apply _
  rw [Finsupp.mapDomain_comp, ← e₃]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ') e₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (spec (σ : κ →+* κ) ≫ ·) e₂).trans (Category.assoc _ _ _).symm)))

omit [Algebra K F] [IsScalarTower K κ F] [IsScalarTower L κ F] [IsScalarTower K L κ] in
theorem acts_unique [IsAlgClosed κ] (hd : StDescend) (j : IsJacobian x s) {τ : Gal(L/K)} {ρ ρ' : A.X.left ⟶ A.X.left} {σ : Gal(κ/K)}
    {t : RingAut F} (a : Above σ τ) (l : Lifts J σ t) (h : Acts J s τ ρ) (h' : Acts J s τ ρ') : ρ = ρ' := by
  have : A.X.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from A.X.hom]; infer_instance⟩
  refine hd.ext L κ A _ ρ ρ' fun y => ?_
  obtain ⟨D, hD, rfl⟩ := j.onto y
  obtain ⟨r, m⟩ := exists_moves l
  obtain ⟨r', m'⟩ := exists_moves (lifts_inv l)
  have d := (deg_map r' D).trans hD
  have := (h _ _ _ a l m _ d).trans (h' _ _ _ a l m _ d).symm
  rwa [← Finsupp.mapDomain_comp, (m.mul m').unique Moves.one (mul_inv_cancel t), Finsupp.mapDomain_id] at this

omit [Algebra K F] [IsScalarTower K κ F] in
theorem exists_acts [CharZero κ] [IsAlgClosed κ] [Algebra.IsAlgebraic L κ] (hv : StValue) (ha : Albanese) (hF : Fn κ F)
    (hl : ∀ σ : Gal(κ/K), ∃ t, Lifts J σ t) (j : IsJacobian x s) (hc : ∀ θ, Commutes J s θ) {σ : Gal(κ/K)} {τ : Gal(L/K)} (a : Above σ τ) :
    ∃ ρ : A.X.left ⟶ A.X.left, Acts J s τ ρ ∧ ρ ≫ A.X.hom = A.X.hom ≫ spec (τ : L →+* L) ∧
      (1 : Over.mk (𝟙 (Spec (.of L))) ⟶ A.X).left ≫ ρ = spec (τ : L →+* L) ≫ (1 : Over.mk (𝟙 (Spec (.of L))) ⟶ A.X).left := by
  obtain ⟨t, l⟩ := hl σ
  obtain ⟨r, m⟩ := exists_moves l
  obtain ⟨r', m'⟩ := exists_moves (lifts_inv l)
  obtain ⟨B, pr, h, -⟩ := base_change.1 L L (τ : L →+* L) A.X
  have iτ : IsIso (spec (τ : L →+* L)) := inferInstanceAs (IsIso (Spec.map τ.toRingEquiv.toCommRingCatIso.hom))
  have ipr : IsIso pr := h.isPullback.isIso_fst_of_isIso
  obtain ⟨x', hx'⟩ := h.exists_up (specOver L F) (spec (t : F →+* F) ≫ x.left) <|
    (Category.assoc _ _ _).trans ((congrArg (spec (t : F →+* F) ≫ ·) (Over.w x)).trans (spec_sq fun c => by
      change t (algebraMap L F c) = algebraMap L F (τ c)
      rw [IsScalarTower.algebraMap_apply L κ F, l.1, a, ← IsScalarTower.algebraMap_apply]))
  obtain ⟨e, he⟩ := h.points (specOver L κ) (spec (σ : κ →+* κ) ≫ spec (algebraMap L κ)) (spec_sq a)
  let w : Over.mk (spec (σ : κ →+* κ) ≫ spec (algebraMap L κ)) ⟶ specOver L κ := Over.homMk (spec (σ : κ →+* κ)) rfl
  obtain ⟨s', hs'⟩ : ∃ s' : DivHom κ F B, ∀ D, (s' (ofAdd D)).left ≫ pr = spec (σ : κ →+* κ) ≫ (s (ofAdd (D.mapDomain r'))).left := by
    refine ⟨e.symm.toMonoidHom.comp (MonoidHom.mk' (fun D => w ≫ s (ofAdd (D.toAdd.mapDomain r'))) fun D D' => ?_), fun D => ?_⟩
    · rw [toAdd_mul, Finsupp.mapDomain_add, ofAdd_add, map_mul, MonObj.comp_mul]
    · exact (he _).symm.trans (congrArg (·.left) (e.apply_symm_apply _))
  have sum : IsSum x' s' := fun W => by
    have v := hv.comap κ F hF κ F hF (σ : κ →+* κ) (t : F →+* F) _ _ _ (r' W) W l.1 (m' W) (j.sum (r' W))
    have e₁ := hs' (Finsupp.single W 1)
    rw [Finsupp.mapDomain_single] at e₁
    have v' := value_comp ((congrArg₂ (Value · W ·) hx' e₁).mpr v) (inv pr)
    have c : ∀ {T : Scheme.{0}} (z : T ⟶ B.X.left), (z ≫ pr) ≫ inv pr = z := fun z => by simp
    exact (congrArg₂ (Value · W ·) (c _) (c _)).mp v'
  have hc' : ∀ θ, Commutes J s' θ := fun θ u n lu mu D hD => h.hom_ext <| by
    have a₀ : Above (θ.restrictScalars K) (1 : Gal(L/K)) := θ.commutes
    have l₀ : Lifts J (θ.restrictScalars K) u := lu
    have a₂ := (a.inv.mul a₀).mul a
    rw [_root_.mul_one, inv_mul_cancel] at a₂
    have l₂ := lifts_mul (lifts_mul (lifts_inv l) l₀) l
    obtain ⟨n₂, m₂⟩ := exists_moves l₂
    have c : r' ∘ n = n₂ ∘ r' := (m'.mul mu).unique (m₂.mul m') (mul_inv_cancel_right _ _).symm
    have e₁ := (Category.comp_id _).symm.trans (acts_one hc _ _ _ a₂ l₂ m₂ _ ((deg_map r' D).trans hD))
    have e₂ := hs' (D.mapDomain n)
    rw [← Finsupp.mapDomain_comp, c, Finsupp.mapDomain_comp] at e₂
    have e₃ : spec (σ : κ →+* κ) ≫ spec ((σ⁻¹ * θ.restrictScalars K * σ : Gal(κ/K)) : κ →+* κ) =
        spec (θ : κ →+* κ) ≫ spec (σ : κ →+* κ) := spec_sq fun c => σ.apply_symm_apply _
    exact e₂.trans ((congrArg (spec (σ : κ →+* κ) ≫ ·) e₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) e₃).trans ((Category.assoc _ _ _).trans
        ((congrArg (spec (θ : κ →+* κ) ≫ ·) (hs' D)).symm.trans (Category.assoc _ _ _).symm)))))
  obtain ⟨φ, hφ, e₀⟩ := ha κ F hF L inferInstance J A B x s x' s' (fun θ => hl (θ.restrictScalars K)) j sum hc hc'
  refine ⟨φ.left ≫ pr, ?_, by rw [Category.assoc, h.isPullback.w, Over.w_assoc], ?_⟩
  · have := acts_mul (ρ := φ.left ≫ pr) a l m (fun D hD => by
      have e₁ := hs' (D.mapDomain r)
      rw [← Finsupp.mapDomain_comp, (m'.mul m).unique Moves.one (inv_mul_cancel t), Finsupp.mapDomain_id,
        ← e₀ _ ((deg_map r D).trans hD)] at e₁
      exact (Category.assoc _ _ _).symm.trans e₁) (acts_one hc)
    rwa [_root_.mul_one, Category.comp_id] at this
  · have o := h.one_left (Over.mk (𝟙 (Spec (.of L)))) (Over.mk (𝟙 (Spec (.of L)))) (spec (τ : L →+* L))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    rw [← MonObj.one_comp φ] at o
    exact (Category.assoc _ _ _).symm.trans o.symm

end SemilinearAction₂
end SectionsAndComplements.Jac
