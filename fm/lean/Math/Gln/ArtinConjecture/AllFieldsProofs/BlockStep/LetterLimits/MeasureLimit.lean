import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LetterLimits.OperatorLimit
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
namespace ArtinAllFieldsProofs.MeasureFamilyLimit
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {T : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, IsSt p (R j)]
  {A : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] {x : StageRingProduct R →+* A}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : T.LevelClassGroup →ₜ* G)

variable (T) in
def Lin (μ : ∀ i : StageIndex₂, ((Af D.K)ˣ → R i.1) → R i.1) : Prop :=
  ∀ (i : StageIndex₂) a b, IsClassFn (D.lev T i.2) a → IsClassFn (D.lev T i.2) b → ∀ c : R i.1, μ i (c • a + b) = c * μ i a + μ i b

variable (x) in
def val (μ : ∀ i : StageIndex₂, ((Af D.K)ˣ → R i.1) → R i.1) (l : G → A) : A :=
  x fun i => μ i (Classical.epsilon (D.Approx x (l ∘ π)) i)

variable (A) in
def ind (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup) : G → A := fun g => if (g : G ⧸ U.toSubgroup) = c then 1 else 0

theorem isLetter_ind (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup) : CyclicPatchedModules.IsLetter (ind A U c) := fun n =>
  ⟨U, fun g h m => by
    have e : ((g * h : G) : G ⧸ U.toSubgroup) = (g : G ⧸ U.toSubgroup) := QuotientGroup.mk_mul_of_mem g m
    simp [ind, e]⟩

variable {μ : ∀ i : StageIndex₂, ((Af D.K)ˣ → R i.1) → R i.1} (hx : Pat.IsLim StageUltrafilter₃ x) (lin : Lin D T μ)
include hx lin

omit π in
theorem mu_congr {la la' : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1}
    (h : ∀ i, IsClassFn (D.lev T i.2) (la i)) (h' : ∀ i, IsClassFn (D.lev T i.2) (la' i))
    (e : ∀ a : StageIndex₂ → (Af D.K)ˣ, x (fun i => la i (a i)) = x fun i => la' i (a i)) :
    x (fun i => μ i (la i)) = x fun i => μ i (la' i) := by
  obtain ⟨r, g, z, m⟩ := hx.exists_gen (𝔟 := ⊥) (f := fun i a => la i a - la' i a) fun a => by
    refine Ideal.mem_bot.2 ?_
    rw [show (fun i => la i (a i) - la' i (a i)) = (fun i => la i (a i)) - fun i => la' i (a i) from rfl, map_sub, e a, sub_self]
  let c (i : StageIndex₂) : R i.1 → Fin r → R i.1 := Function.invFun fun c : Fin r → R i.1 => ∑ t, c t * g t i
  let d (t : Fin r) (i : StageIndex₂) : (Af D.K)ˣ → R i.1 := fun a => c i (la i a - la' i a) t
  have key : (fun i => μ i (la i)) = ∑ t, g t * (fun i => μ i (d t i)) + fun i => μ i (la' i) := by
    funext i
    have k := (lin_sum (Z := μ i) (V := D.lev T i.2) (lin i) Finset.univ (fun t => g t i) (f := fun t => d t i) (g := la' i)
      (fun t => Pat.cls_comp₂ (h i) (h' i) fun u v => c i (u - v) t) (h' i)).2
    simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
    refine Eq.trans (congrArg (μ i) ?_) k
    funext a
    have := Function.invFun_eq (f := fun c : Fin r → R i.1 => ∑ t, c t * g t i) (Ideal.mem_span_range_iff_exists_fun.1 (m i a))
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← sub_add_cancel (la i a) (la' i a), ← this]
    exact congrArg (· + _) (Finset.sum_congr rfl fun t _ => mul_comm _ _)
  rw [key, map_add, map_sum, Finset.sum_eq_zero fun t _ => by rw [map_mul, Ideal.mem_bot.1 (z t), zero_mul], zero_add]

theorem val_eq {l : G → A} {la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1} (h : D.Approx x (l ∘ π) la) :
    x (fun i => μ i (la i)) = val D x π μ l := by
  have h₀ : D.Approx x (l ∘ π) _ := Classical.epsilon_spec (p := fun la => D.Approx x (l ∘ π) la) ⟨la, h⟩
  exact mu_congr D hx lin h.cls h₀.cls fun a => (h.lim a).trans (h₀.lim a).symm

theorem val_lin {l l' : G → A} (hl : CyclicPatchedModules.IsLetter l) (hl' : CyclicPatchedModules.IsLetter l') (a : A) :
    val D x π μ (a • l + l') = a * val D x π μ l + val D x π μ l' := by
  obtain ⟨b, rfl⟩ := hx.surj a
  obtain ⟨la, h⟩ := D.exists_approx hx (hl.comp π)
  obtain ⟨la', h'⟩ := D.exists_approx hx (hl'.comp π)
  have h₃ : D.Approx x ((x b • l + l') ∘ π) fun i => b i • la i + la' i := by
    refine ⟨fun i => Pat.cls_comp₂ (h.cls i) (h'.cls i) fun u v => b i * u + v, fun c => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    refine (map_add x _ _).trans (congrArg₂ _ ((map_mul x b _).trans ?_) (h'.lim c))
    exact congrArg _ (h.lim c)
  rw [← val_eq D π hx lin h, ← val_eq D π hx lin h', ← val_eq D π hx lin h₃, ← map_mul, ← map_add]
  exact congrArg x (funext fun i => lin i _ _ (h.cls i) (h'.cls i) (b i))

theorem val_zero : val D x π μ (0 : G → A) = 0 := by
  have h := val_lin D π hx lin (CyclicPatchedModules.isLetter_const (G := G) (0 : A)) (CyclicPatchedModules.isLetter_const (G := G) (0 : A)) 1
  rw [one_mul, one_smul] at h
  have e : ((fun _ => 0) + fun _ => 0 : G → A) = fun _ => 0 := funext fun _ => add_zero 0
  rw [e] at h
  exact left_eq_add.1 h

theorem val_sum {ι : Type} (s : Finset ι) (a : ι → A) {k : ι → G → A} (h : ∀ t, CyclicPatchedModules.IsLetter (k t)) :
    val D x π μ (∑ t ∈ s, a t • k t) = ∑ t ∈ s, a t * val D x π μ (k t) := by
  induction s using Finset.cons_induction with
  | empty => simpa using val_zero D π hx lin
  | cons t s _ ih =>
    simp only [Finset.sum_cons, ← ih]
    exact val_lin D π hx lin (h t) (CyclicPatchedModules.LetterLinearForms.sum s fun u => (h u).smul (a u)) _

theorem val_sub_mem {l l' : G → A} (hl : CyclicPatchedModules.IsLetter l) (hl' : CyclicPatchedModules.IsLetter l') (n : ℕ)
    (m : ∀ g, l g - l' g ∈ maximalIdeal A ^ n) : val D x π μ l - val D x π μ l' ∈ maximalIdeal A ^ n := by
  obtain ⟨r, a, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal A ^ n))
  obtain ⟨k, hk, ek⟩ := (CyclicPatchedModules.LetterLinearForms.sub hl hl').exists_sum a fun g => e.ge (m g)
  have h := val_lin D π hx lin (CyclicPatchedModules.LetterLinearForms.sub hl hl') hl' 1
  rw [one_smul, sub_add_cancel, one_mul] at h
  rw [h, add_sub_cancel_right, ek, val_sum D π hx lin _ _ hk]
  exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_right _ _ (e.le (Submodule.subset_span ⟨t, rfl⟩))

theorem exists_limit : ∃ m : Iwasawa A G, ∀ U : OpenSubgroup G, ∀ c, (Iwasawa.proj U m).coeff c = val D x π μ (ind A U c) := by
  have fin (U : OpenSubgroup G) : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let ft (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
  refine ⟨Iwasawa.mk (fun U => ∑ c, MonoidAlgebra.single c (val D x π μ (ind A U c))) fun U V le => ?_, fun U c => ?_⟩
  · rw [map_sum]
    refine (Finset.sum_fiberwise Finset.univ (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) le) _).symm.trans (Finset.sum_congr rfl fun d _ => ?_)
    have e : ind A V d = ∑ c ∈ Finset.univ.filter (fun c => QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) le c = d), (1 : A) • ind A U c := by
      funext g
      simp only [ind, Finset.sum_apply, Pi.smul_apply, one_smul, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, QuotientGroup.map_mk, MonoidHom.id_apply]
      rfl
    rw [e, val_sum D π hx lin _ _ (isLetter_ind U)]
    simp only [one_mul]
    rw [show MonoidAlgebra.single d (∑ c ∈ _, val D x π μ (ind A U c)) = _ from map_sum (MonoidAlgebra.singleAddHom d) _ _]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [Iwasawa.transition_single]
    rw [← (Finset.mem_filter.1 hc).2]
    rfl
  · simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]


theorem exists_measure : ∃ m : Iwasawa A G, ∀ (R' : ℕ → Type) [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, IsSt p (R' j)] (A' : Type) [CommRing A'] [ArtinSoluble.CA.IsCNL A']
    (x' : StageRingProduct R' →+* A') (_ : Pat.IsLim StageUltrafilter₃ x') (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) (f : A →+* A') (_ : ∀ a : StageRingProduct R, x' (fun i => φ i (a i)) = f (x a))
    (μ' : ∀ i : StageIndex₂, ((Af D.K)ˣ → R' i.1) → R' i.1), Lin D T μ' →
      (∀ (i : StageIndex₂) a, IsClassFn (D.lev T i.2) a → μ' i (φ i ∘ a) = φ i (μ i a)) →
      ∀ l la, CyclicPatchedModules.IsLetter l → D.Approx x' (l ∘ π) la → x' (fun i => μ' i (la i)) = CyclicPatchedModules.integ (Iwasawa.mapCoeff _ f m) l := by
  obtain ⟨m, hm⟩ := exists_limit D π hx lin
  refine ⟨m, fun R' _ _ _ A' _ _ x' hx' φ f comm μ' lin' ext l la hl h => ?_⟩
  rw [val_eq D π hx' lin' h, ← sub_eq_zero]
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A').ne_top).le (Ideal.mem_iInf.2 fun n => ?_)
  obtain ⟨U, hU⟩ := hl n
  have fin : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let ft := Fintype.ofFinite (G ⧸ U.toSubgroup)
  let c (q : G ⧸ U.toSubgroup) : A' := l q.out
  have near (g : G) : l g - c g ∈ maximalIdeal A' ^ n := by
    obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    simpa only [c, e, ← neg_sub (l g), neg_mem_iff] using neg_mem (hU g u hu)
  have k := hl.integ_spec (Iwasawa.mapCoeff _ f m) n U c near
  have map_ind (q) : val D x' π μ' (ind A' U q) = f (val D x π μ (ind A U q)) := by
    obtain ⟨lb, hb⟩ := D.exists_approx hx ((isLetter_ind (A := A) U q).comp π)
    have hb' : D.Approx x' (ind A' U q ∘ π) fun i => φ i ∘ lb i := ⟨fun i => Pat.cls_comp (hb.cls i) _, fun a => by
      refine (comm fun i => lb i (a i)).trans ?_
      rw [hb.lim a]; simp only [Function.comp_apply, ind]; split_ifs <;> simp⟩
    rw [← val_eq D π hx' lin' hb', ← val_eq D π hx lin hb, ← comm]
    exact congrArg x' (funext fun i => ext i _ (hb.cls i))
  have es : (∑ q, c q • ind A' U q) = fun g : G => c g := by
    funext g
    simp [ind, Finset.sum_apply]
  have s := val_sub_mem D π hx' lin' hl (CyclicPatchedModules.LetterLinearForms.sum Finset.univ fun q => (isLetter_ind U q).smul (c q)) n (fun g => by rw [es]; exact near g)
  rw [val_sum D π hx' lin' _ _ (isLetter_ind U)] at s
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at k
  simp only [Iwasawa.proj_mapCoeff, MonoidAlgebra.coeff_mapRingHom, Finsupp.mapRange_apply, hm, ← map_ind, mul_comm _ (c _)] at k
  simpa using sub_mem s k

end ArtinAllFieldsProofs.MeasureFamilyLimit
