import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) {S S' : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {χ' : (Af K)ˣ →* R'ˣ} {la : (Af K)ˣ → R}
namespace LatticeCoefficients
open Lc

scoped instance commGL {A : Type} [CommRing A] : CommGroup (GL (Fin 1) A) where
  toGroup := Units.instGroup
  mul_comm a b := by ext i j; simp [mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]

theorem diag_det (a : GA K 1) : Cx.diag (fun _ => a.det) = a := by
  ext i j : 2; simp [val_diag, Subsingleton.elim i 0, Subsingleton.elim j 0]

variable (p S) in
def lt : GA K 1 →* GA K 1 ⧸ latOne p S := QuotientGroup.mk' _

variable (S χ) in
def w : GA K 1 →* Rˣ := χ.comp ((part S).comp X.cls)

variable {a ℓ ℓ' : GA K 1} {f : GA K 1 → R} {M : Type} [AddCommGroup M] [Module R M]

theorem lt_eq : lt p S ℓ = lt p S a ↔ ℓ⁻¹ * a ∈ latOne p S := QuotientGroup.eq
theorem lt_eq_one : lt p S a = 1 ↔ a ∈ latOne p S := QuotientGroup.eq_one_iff _
@[simp] theorem lt_out (x : GA K 1 ⧸ latOne p S) : lt p S x.out = x := x.out_eq
@[simp] theorem lt_part : lt p S (part S a) = 1 := lt_eq_one.2 (Lat.part_mem a)
@[simp] theorem lt_compl : lt p S (part Sᶜ a) = lt p S a := by
  simpa only [map_mul, lt_part, one_mul] using congrArg (lt p S) (part_mul_compl S a)
@[simp] theorem w_part : w X S χ (part S a) = w X S χ a := by simp [w, cls_part, part_part]
@[simp] theorem w_compl : w X S χ (part Sᶜ a) = 1 := by simp [w, cls_part, part_part]
@[simp] theorem w_one : w X S (1 : (Af K)ˣ →* Rˣ) = 1 := rfl
theorem w_emb (γ : GeneralLinearOver K 1) : w X S χ (X.emb γ) = χ (part S (princ γ.det)) := by rw [← X.cls_emb]; rfl

theorem delta_eq : delta X S χ ℓ a = if lt p S ℓ = lt p S a then (w X S χ a)⁻¹.val else 0 := if_congr lt_eq.symm rfl rfl

theorem wt_eq {t} (h : X.IsTri a t) : X.wt S (fun _ : Fin 1 => χ) t = (w X S χ a)⁻¹ := by
  obtain rfl : a = X.nat (Cx.diag t) := Units.ext (Matrix.ext fun i j => h i j (Subsingleton.elim _ _).le)
  simp [Side.wt, w, cls_nat, det_diag]

theorem ps_eq (h : f ∈ X.ps R S fun _ => χ) (e : lt p S ℓ = lt p S a) : w X S χ ℓ * f ℓ = w X S χ a * f a := by
  obtain ⟨l, rfl⟩ := mul_left_surjective ℓ a
  simp only [lt_eq, inv_mul_cancel_left] at e
  have t : X.IsTri l fun _ => (X.nat l).det := fun i j _ => by rw [diag_det, X.nat_nat]
  have a := h.2.1 _ e (ℓ * part S l)
  have b := h.1 ℓ l _ t 1
  simp only [part_part, Set.inter_self, mul_assoc, part_mul_compl, one_mul, map_one, mul_one, wt_eq X t] at a b
  simp [a, b, mul_assoc]

theorem ρ_delta (γ ℓ) : (X.one S χ).ρ γ (delta X S χ ℓ) = (w X S χ (X.emb γ) : R) • delta X S χ (X.emb γ * ℓ) := by
  ext a
  simp only [Side.sys_ρ, Pi.smul_apply, delta_eq, map_mul, map_inv, eq_inv_mul_iff_mul_eq]
  split_ifs <;> simp [mul_comm]

theorem delta_congr (e : lt p S ℓ = lt p S ℓ') : delta X S χ ℓ = delta X S χ ℓ' := by ext; simp only [delta_eq, e]

theorem mem_null {s} : f ∈ (X.one S χ).null s ↔ f = 0 := by simp [Side.alive, Side.Allows, funext_iff]

variable (S χ) in
def pair (θ : GA K 1 → M) (f : GA K 1 → R) : M := ∑ᶠ x : GA K 1 ⧸ latOne p S, (w X S χ x.out * f x.out) • θ x.out

theorem pair_lin (θ : GA K 1 → M) : LinOn (X.ps R S fun _ => χ) (pair X S χ θ) := by
  have fin {f : GA K 1 → R} (h : f ∈ X.ps R S fun _ => χ) :
      (Function.support fun x : GA K 1 ⧸ latOne p S => (w X S χ x.out * f x.out) • θ x.out).Finite := by
    obtain ⟨T, k⟩ : ∃ T : Finset _, ∀ x, f x ≠ 0 → lt p S x ∈ T := Lat.finite h
    exact T.finite_toSet.subset fun x ne => by simpa using k x.out fun e => ne (by simp [e])
  refine ⟨fun f hf g hg => ?_, fun r f hf => ?_⟩
  · simp only [pair, Pi.add_apply, mul_add, add_smul]; exact finsum_add_distrib (fin hf) (fin hg)
  · simp only [pair, smul_finsum' r (fin hf), Pi.smul_apply, smul_eq_mul, smul_smul, mul_left_comm r]

theorem pair_delta {θ : GA K 1 → M} (h : ∀ a, lt p S a = lt p S ℓ → θ a = θ ℓ) : pair X S χ θ (delta X S χ ℓ) = θ ℓ := by
  rw [pair, finsum_eq_single _ (lt p S ℓ) fun x ne => by simp [delta_eq, ne.symm]]
  simp [delta_eq, h _ (lt_out _)]

theorem pic_eq : (ℓ' : Pic X S) = ℓ ↔ ∃ γ, lt p S ℓ' = lt p S (X.emb γ * ℓ) := by
  rw [eq_comm, QuotientGroup.eq, Subgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, _, ⟨γ, rfl⟩, e⟩
    exact ⟨γ, by rw [← eq_inv_mul_iff_mul_eq.1 e]; simp [lt_eq_one.2 hy, mul_comm]⟩
  · rintro ⟨γ, e⟩
    exact ⟨_, lt_eq.1 e.symm, _, ⟨γ, rfl⟩, by rw [mul_right_comm, _root_.mul_inv_rev, inv_mul_cancel_right]⟩

variable (S χ) in
structure Rels (θ : GA K 1 → List (SubspaceFlagVertex K 1) → M) : Prop where
  nil : ∀ ℓ, θ ℓ [] = 0
  move : ∀ (γ : GeneralLinearOver K 1) ℓ ℓ' s, lt p S ℓ' = lt p S (X.emb γ * ℓ) → (w X S χ (X.emb γ) : R) • θ ℓ' (s.map (γ • ·)) = θ ℓ s

variable {X} in
theorem Rels.pair_delta {θ : _ → _ → M} (k : Rels X S χ θ) (ℓ s) : pair X S χ (θ · s) (delta X S χ ℓ) = θ ℓ s :=
  LatticeCoefficients.pair_delta X fun a e => by simpa using k.move 1 ℓ a s (by simpa)

theorem isRankOneCharacter_map (h : Ok p S χ) {φ : R →+* R'} (e : ∀ x, φ (χ (part S x)) = χ' (part S x)) : Ok p S χ' :=
  ⟨h.lev, by simpa using h.nil.map φ, fun i => by convert (h.smooth i).comp (Units.map φ.toMonoidHom) using 1; ext x; exact (e x).symm⟩

theorem map_delta {φ : R →+* R'} (e : ∀ x, φ (χ (part S x)) = χ' (part S x)) : φ ∘ delta X S χ ℓ = delta X S χ' ℓ := by
  ext a; simp only [Function.comp, delta, apply_ite φ, MonoidHom.inv_apply, ← map_inv, e, map_zero]

variable (h : Ok p S χ)
include h

theorem delta_mem (ℓ) : delta X S χ ℓ ∈ X.ps R S fun _ => χ := by
  refine ⟨fun x b t k y => ?_, fun u m x => ?_, ?_, _,
    (isCompact_cong (p := p)).image (continuous_const_mul (part Sᶜ ℓ)), fun x k => if_neg fun e => k ⟨_, e, by simp⟩⟩
  · simp [wt_eq X k, delta_eq, mul_assoc]
  · simp [delta_eq, lt_eq_one.2 (Lat.of_cong (S := S) m)]
  · filter_upwards [((h.smooth 0).comp_continuous (continuous_cls (N := 1) X)).eventually_eq 1,
      (Lat.isOpen (p := p) (n := 1) (S := S)).mem_nhds (one_mem _)] with x (e : w X S χ x = w X S χ 1) m a
    simp [delta_eq, e, lt_eq_one.2 m]

theorem ps_ind {P : (GA K 1 → R) → Prop} (of : ∀ (r : R) ℓ, P (r • delta X S χ ℓ))
    (add : ∀ f ∈ X.ps R S fun _ => χ, ∀ g ∈ X.ps R S fun _ => χ, P f → P g → P (f + g)) : ∀ f ∈ X.ps R S fun _ => χ, P f := fun f m => by
  obtain ⟨T, k⟩ : ∃ T : Finset _, ∀ x, f x ≠ 0 → lt p S x ∈ T := Lat.finite m
  have : ∑ x ∈ T, (w X S χ x.out * f x.out) • delta X S χ x.out = f := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, delta_eq, lt_out, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [ps_eq X m (lt_out _), mul_right_comm, Units.mul_inv, one_mul]
    exact ite_eq_left_iff.2 fun n => (of_not_not (mt (k a) n)).symm
  rw [← this]
  exact (Finset.sum_induction _ (fun f => (f ∈ X.ps R S fun _ => χ) ∧ P f) (fun f g a b => ⟨add_mem a.1 b.1, add f a.1 g b.1 a.2 b.2⟩)
    ⟨zero_mem _, by simpa using of 0 1⟩ fun _ _ => ⟨Submodule.smul_mem _ _ (delta_mem X h _), of _ _⟩).2

theorem eqv {F G : _ → M} (hF : LinOn (X.ps R S fun _ => χ) F) (hG : LinOn (X.ps R S fun _ => χ) G) {γ}
    (e : ∀ ℓ, (w X S χ (X.emb γ) : R) • F (delta X S χ (X.emb γ * ℓ)) = G (delta X S χ ℓ)) :
    ∀ f ∈ X.ps R S fun _ => χ, F ((X.one S χ).ρ γ f) = G f := by
  have v : (X.one S χ).Valid := X.valid_sys
  refine ps_ind X h (fun r ℓ => ?_) fun f hf g hg a b => ?_
  · rw [(v.lin γ).map_smul, ρ_delta, smul_smul, hF.smul _ _ (delta_mem X h _), hG.smul _ _ (delta_mem X h _), ← e, smul_smul]
  · rw [(v.lin γ).map_add, hF.add _ (v.sub_act γ [] f hf) _ (v.sub_act γ [] g hg), hG.add f hf g hg, a, b]

theorem isCo_pair {θ : _ → _ → M} (k : Rels X S χ θ) : (X.one S χ).IsCo fun s => pair X S χ (θ · s) where
  nil := by simp [pair, k.nil]
  lin _ := pair_lin X _
  null _ _ _ m := (mem_null X).1 m ▸ (pair_lin X _).zero
  inv γ s f m _ := eqv X h (pair_lin X _) (pair_lin X _) (fun ℓ => by rw [k.pair_delta, k.pair_delta]; exact k.move γ ℓ _ s rfl) f m

theorem desc_gen {θ : _ → _ → M} (k : Rels X S χ θ) (ℓ s) : Sys.desc _ (fun s => pair X S χ (θ · s)) (gen X S χ ℓ s) = θ ℓ s :=
  ((isCo_pair X h k).desc_of (delta_mem X h ℓ)).trans (k.pair_delta ℓ s)

theorem rels_gen : Rels X S χ (gen X S χ) := ⟨fun _ => Sys.of_nil, fun γ ℓ ℓ' s e => by
  have c := (X.one S χ).isCo_of
  rw [gen, gen, ← c.inv γ s _ (delta_mem X h ℓ) (X.valid_sys.sub_act _ _ _ (delta_mem X h ℓ)), ρ_delta,
    (c.lin _).smul _ _ (delta_mem X h _), delta_congr X e]; rfl⟩

theorem isMap (h' : Ok p S' χ) (ew : w X S' χ = w X S χ) {F} (lin : LinOn (X.ps R S fun _ => χ) F) (g : GA K 1)
    (e : ∀ ℓ, F (delta X S χ ℓ) = delta X S' χ (g * ℓ)) : (X.one S χ).IsMap (X.one S' χ) id id F where
  act _ _ := rfl
  lin _ _ := lin
  eqv γ _ _ := eqv X h lin (G := fun f => (X.one S' χ).ρ γ (F f))
    ⟨fun f a g b => by rw [lin.add f a g b]; rfl, fun r f a => by rw [lin.smul r f a]; rfl⟩ fun ℓ => by rw [e, e, ρ_delta, ew, mul_left_comm]
  sub _ _ := ps_ind X h (fun r ℓ => by rw [lin.smul _ _ (delta_mem X h ℓ), e]; exact Submodule.smul_mem _ _ (delta_mem X h' _))
    fun f a g b => by rw [lin.add f a g b]; exact add_mem
  null _ _ _ _ m := (mem_null X).2 ((mem_null X).1 m ▸ lin.zero)

theorem isChange {φ : R →+* R'} (e : ∀ x, φ (χ (part S x)) = χ' (part S x)) : IsChange φ.toSemilinearMap (X.one S χ) (X.one S χ') := by
  refine ⟨rfl, fun _ _ => rfl, fun _ => ps_ind X h (fun r ℓ => ?_) fun f _ g _ a b => ?_, fun s f m a k => ?_⟩
  · rw [show φ.toSemilinearMap ∘ (r • delta X S χ ℓ) = φ r • φ ∘ delta X S χ ℓ from funext fun _ => φ.map_mul _ _, map_delta X e]
    exact Submodule.smul_mem _ _ (delta_mem X (isRankOneCharacter_map h e) ℓ)
  · rw [map_comp_add]; exact add_mem a b
  · exact (congrArg φ (m a k)).trans φ.map_zero

theorem exists_coords : ∃ F : (X.one S χ).Ch →ₗ[R] Pic X S × List (SubspaceFlagVertex K 1) →₀ R, ∀ (c : Pic X S) s, s ≠ [] → ∃ γ : GeneralLinearOver K 1, X.emb γ ∈ latOne p S ∧
    F (gen X S χ c.out s) = .single (c, s.map (γ • ·)) (χ (part S (princ γ.det)) : R) := by
  choose σ hσ using fun x : GA K 1 ⧸ latOne p S => (pic_eq X).1 (QuotientGroup.out_eq' (x.out : Pic X S))
  obtain ⟨Γ, mv, un⟩ : ∃ Γ : GA K 1 → SubspaceFlagVertex K 1 → GeneralLinearOver K 1, (∀ γ ℓ ℓ' v, lt p S ℓ' = lt p S (X.emb γ * ℓ) → Γ ℓ v = Γ ℓ' (γ • v) * γ) ∧
      ∀ (c : Pic X S) v, X.emb (Γ c.out v) ∈ latOne p S := by
    refine ⟨fun ℓ v => σ (lt p S (X.emb v.g⁻¹ * ℓ)) * v.g⁻¹, fun γ ℓ ℓ' v e => ?_, fun c v => ?_⟩
    · simp [show (γ • v).g = γ * v.g from rfl, e, mul_assoc]
    · have := hσ (lt p S (X.emb v.g⁻¹ * c.out))
      rw [(pic_eq X).2 ⟨v.g⁻¹, lt_out _⟩, QuotientGroup.out_eq'] at this
      simpa only [← lt_eq_one, map_mul, lt_out, ← mul_assoc, right_eq_mul] using this
  have k : Rels X S χ fun (ℓ : GA K 1) s => if s = [] then 0 else
      Finsupp.single ((ℓ : Pic X S), s.map (Γ ℓ s.headI • ·)) (w X S χ (X.emb (Γ ℓ s.headI)) : R) := ⟨by simp, fun γ ℓ ℓ' s e => by
    cases s with
    | nil => simp
    | cons v s => simp [mv γ ℓ ℓ' v e, (pic_eq X).2 ⟨γ, e⟩, Function.comp_def, mul_smul, mul_comm (w X S χ (X.emb γ) : R), -Finsupp.single_mul]⟩
  exact ⟨_, fun c s ne => ⟨_, un c s.headI, (desc_gen X h k _ _).trans (by rw [if_neg ne, QuotientGroup.out_eq', w_emb])⟩⟩

end ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
