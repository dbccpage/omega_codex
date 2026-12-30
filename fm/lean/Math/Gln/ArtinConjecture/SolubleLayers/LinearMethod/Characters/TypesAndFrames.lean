import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardTypes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ModelCoordinates
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

namespace TypesAndFrames
open Z (periodOf)
open Z.Std
variable (B)
theorem root_ne : B.root ≠ 0 := fun e => by simpa [e] using B.im_root
theorem half_mul (a b : GQ) : a * b ∈ half B t ↔ (a ∈ half B true ↔ b ∈ half B t) := by
  rcases B.root_cases a with x | x <;> rcases B.root_cases b with y | y <;> simp [half, x, y, CharZero.neg_eq_self_iff, root_ne]
theorem half_not : half B (!t) = (half B t)ᶜ := by ext; cases t <;> simp [half]
theorem mem_F₀ {g : GQ} : g ∈ B.F₀.fixingSubgroup ↔ g ∈ half B true := by
  have : toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ B.F₀.fixingSubgroup ↔ _ := B.mem_E₀ (x := ofAbsGaloisRat p g)
  simpa [half] using this
theorem half_inv {g : GQ} : g⁻¹ ∈ half B true ↔ g ∈ half B true := by rw [← mem_F₀, ← mem_F₀]; exact inv_mem_iff
theorem isType (t) : IsType p (biquadraticSubgroup B) (half B t) := by
  have E := isType_base B.toZ
  refine ⟨fun g => ⟨E.1 g, (mem_F₀ B).2 (by simp only [half_mul, half_inv]; tauto)⟩, fun v e g m => ⟨E.2 v e m, (mem_F₀ B).2 ?_⟩,
    fun g h m => by simp [half, ((mem_F₀ B).1 m.2).2 rfl], fun g => by rw [half_mul]; simp [half, B.conj_root_ne]⟩
  refine iff_of_true ((B.root_cases g).resolve_right fun n => B.inert ⟨0, ?_⟩) rfl
  let r : AlgebraicIntegers₃ := ⟨B.root, IsIntegral.of_pow two_pos (B.root_sq ▸ (-B.d₀ : AlgebraicIntegers₃).2)⟩
  have : (g • r - r) * r ∈ v.ideal := Ideal.mul_mem_right _ _ (m r)
  rw [show (g • r - r) * r = (2 * B.d₀ : ℕ) from Subtype.ext (show (g B.root - B.root) * B.root = (2 * B.d₀ : ℕ) by
    rw [n]; push_cast; linear_combination -2 * B.root_sq), ← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at this
  have : p ∣ 2 * B.d₀ := e.symm.dvd.trans (ringChar.dvd this)
  simpa [ZMod.natCast_eq_zero_iff] using ((Nat.coprime_primes Fact.out Nat.prime_two).2 B.odd).dvd_of_dvd_mul_left this
theorem period_ne {G : OpenSubgroup GQ} {Φ} (h : IsType p G Φ) (g) : periodOf B.ι G Φ g ≠ 0 := by
  let a := algebraMap (PadicAlgCl p) ℂ_[p]
  obtain ⟨j, hj⟩ : ∃ j : ℂ ≃+* PadicAlgCl p, ∀ z, a (j z) = B.ι z :=
    ⟨(B.ι.rangeRestrictFieldEquiv.trans (.subfieldCongr (SetLike.ext' B.range_ι))).trans a.rangeRestrictFieldEquiv.symm,
      fun z => a.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  exact h.periodOf_ne B.odd j.symm (fun x => (hj _).symm.trans (congrArg a (j.apply_symm_apply x))) g
def base : Z.Base p := { B.toZ with Ω := _, Ω_ne := period_ne B (isType_base B.toZ) 1 }
theorem base_std : (base B).IsStd := ⟨B.range_ι, rfl⟩
def signedType (t : Bool) : Typ (base B) := ⟨biquadraticSubgroup B, half B t, periodOf B.ι (biquadraticSubgroup B) (half B t)⟩
theorem good' (t) : (signedType B t).Good := have h := isType B t
  ⟨fun _ m => m.1, h.1, h.2, h.3, h.4, fun g k m => by
    have : Z.K.embOf (IntermediateField.fixedField (biquadraticSubgroup B).toSubgroup) (g * k) = Z.K.embOf _ g := RingHom.ext fun x => congrArg (fun x => Qb.toC (g x)) (x.2 ⟨k, m⟩)
    change periodOf _ _ _ _ = periodOf _ _ _ _
    rw [periodOf, this, periodOf], period_ne B h⟩
theorem place_iff {g h} : B.place h = B.place g ↔ ∃ s, B.dec₀ s * g = h := by
  have : (g⁻¹ * h)⁻¹ • B.place g = B.place g ↔ _ := (B.place g).D.inv_mem_iff.trans B.mem_D
  simpa [Base.place, mul_smul, B.dec_apply, mul_assoc] using this
theorem smul_place (k g : 𝔾 p) : k • B.place g = B.place (g * k⁻¹) := by simp [Base.place, mul_smul]
variable {B} (P)
theorem side_eq (h : Ground B K) (v) (s : PadicAbsoluteGaloisGroup₂ p) : side (s.toAlgHom.comp (P.F v).val) = B.side (B.dec₀ s * P.g v) := by
  have := h.le
  rw [show P.F v = B.fld K (P.g v) from (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans (congrArg _ (Subgroup.ext (P.fld v)))]
  exact B.side_eq (P.mem v) s
theorem side_s (h : Ground B K) (v b i) : B.side (B.dec₀ (P.s v b i) * P.g v) = b := (side_eq P h v _).symm.trans ((P.list v).side b i)
theorem mk_eq (v) (s s' : PadicAbsoluteGaloisGroup₂ p) : (↑(B.dec₀ s * P.g v) : 𝔾 p ⧸ K.toSubgroup) = ↑(B.dec₀ s' * P.g v) ↔ s'.toAlgHom.comp (P.F v).val = s.toAlgHom.comp (P.F v).val := by
  simpa [QuotientGroup.eq, B.dec_apply, mul_assoc, AlgHom.ext_iff, AlgEquiv.symm_apply_eq] using (P.fld v (s⁻¹ * s')).symm
theorem reindex {A R I G ι σ : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {F : Families A R I Unit} {e : G → I}
    {Δ : (ι → G) → R} (k : ι ≃ σ) : Gal.IsDet F e Δ → Gal.IsDet F e fun g => Δ (g ∘ k) := fun ⟨n, _, _, D, u, P, h⟩ =>
  by
  let q := Equiv.sumCongr (.refl n) k
  refine ⟨n, ‹_›, ‹_›, D.submatrix id q.symm, fun t => (u t).submatrix id q.symm, fun M _ _ _ _ => ?_,
    fun g => by simp only [h]; rw [← Matrix.det_submatrix_equiv_self q.symm]; congr 1; ext (i | i) j <;> simp [q]⟩
  have : ∀ {m : Type} (D : Matrix m (n ⊕ ι) R) (x : _ → M), mvec (D.submatrix id q.symm) x = mvec D (x ∘ q) := fun D x => funext fun i =>
    (Fintype.sum_equiv q (fun j => D i j • x (q j)) (fun j => D i (q.symm j) • x j) fun j => by simp only [q.symm_apply_apply]).symm
  simp only [this]; exact (P M).comp ((q.symm.arrowCongr (.refl M)).bijective.bijOn_preimage (t := {x | mvec D x = 0}))
theorem mem_contCocycles_ofChar_iff {G H R : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [CommRing R] (f : G →* H) (o : IsHomeomorph f) (χ : H →* Rˣ) (h : H → Unit → R) :
    h ∈ contCocycles R (MatRep.ofChar χ).lin ∅ ↔ (fun g => h (f g)) ∈ (MatRep.ofChar (χ.comp f)).cocycleFam R ∅ R := by
  have c : IsCont R h ↔ IsCont R fun g => h (f g) := by simp only [IsCont, o.surjective.forall, ← o.isOpenEmbedding.map_nhds_eq, eventually_map]
  exact ⟨fun k => ⟨fun a b => (congrArg h (f.map_mul a b)).trans (k.1 _ _), c.1 k.2, nofun⟩,
    fun k => ⟨o.surjective.forall₂.2 fun a b => (congrArg h (f.map_mul a b)).symm.trans (k.1 a b), c.2 k.2, nofun⟩⟩
end TypesAndFrames

variable (B t) in
theorem good : (halfSystemType B t).Good := have h := TypesAndFrames.good' B t; ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

variable (B t) in
theorem isStd : (halfSystemType B t).IsStd := fun _ _ => rfl

theorem typ_bar_eq_typ_not : (halfSystemType B t).bar = halfSystemType B (!t) := by
  have off : ∀ t, ∀ g ∉ half B t, Z.periodOf B.ι (biquadraticSubgroup B) (half B t) g = 1 := fun t g n => by
    have h := TypesAndFrames.isType B t
    rw [← show (IntermediateField.fixedField (biquadraticSubgroup B).toSubgroup).fixingSubgroup = (biquadraticSubgroup B).toSubgroup from InfiniteGalois.fixingSubgroup_fixedField ⟨_, (biquadraticSubgroup B).isClosed⟩] at h
    rw [Z.periodOf]; split_ifs with _ m
    exacts [(n ((Z.Std.IsType.mem_typeOf h).1 m)).elim, rfl, rfl]
  refine congrArg₂ (Typ.mk _) (TypesAndFrames.half_not B).symm (funext fun g => ?_)
  by_cases m : g ∈ half B t
  · exact (off t _ fun k => ((TypesAndFrames.isType B t).4 g).1 k m).trans (off _ _ (by simpa [TypesAndFrames.half_not])).symm
  · rw [TypesAndFrames.half_not]; exact Typ.IsStd.bar (t := TypesAndFrames.signedType B t) (fun _ _ => rfl) (TypesAndFrames.base_std B) (TypesAndFrames.good' B t) g m

theorem mem_half {g : 𝔾 p} : toAbsoluteGalois p g ∈ half B t ↔ B.side g = t := by cases t <;> simp [half, Base.side, B.mem_E₀]

theorem conn_eq : (halfSystemType B t).conn = {v | v.char = p} := by
  refine (B.toZ.placesOf_eq _).trans (subset_antisymm (Set.image_subset_iff.2 fun g _ => B.toZ.char_inducedPlace g) fun v h => ?_)
  obtain ⟨g, rfl⟩ := B.toZ.exists_inducedPlace h
  by_cases m : g ∈ half B t
  · exact ⟨g, m, rfl⟩
  obtain ⟨x, k, e⟩ := B.exists_place (B.place_mem (complexConjugation p))
  obtain ⟨s, rfl⟩ := (TypesAndFrames.place_iff B).1 e
  have n : B.dec₀ s ∉ B.E₀ := fun h => B.complexConjugation_notMem_E₀ ((mul_mem_cancel_left h).1 k)
  refine ⟨B.toZ.loc 1 s * g, (TypesAndFrames.half_mul B _ _).2 (iff_of_false (by simpa [B.mem_E₀, B.dec₀_eq, half] using n) m), ?_⟩
  rw [B.toZ.inducedPlace_mul, (B.toZ.inducedPlace_eq_iff 1 _).2 ⟨s, (one_mul _).symm⟩, ← B.toZ.inducedPlace_mul, one_mul]

theorem mixed_eq : (halfSystemType B t).mixed = {v | v.char = p} := by
  rw [Typ.mixed, conn_eq, show Z.placesOf B.ι (halfSystemType B t).Φᶜ = _ from (congrArg _ (TypesAndFrames.half_not B).symm).trans conn_eq, Set.inter_self]

theorem above_eq : above p {v | v.char = p} = pPlaces p := by
  refine subset_antisymm ?_ fun w h => ?_
  · rintro w ⟨v, m, g, -, rfl⟩; exact (Place.char_smul ..).trans ((Place.char_ofSeq _).trans (congrArg Germ.const m))
  · obtain ⟨v, e, k, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, h⟩
    exact ⟨v, Germ.const_inj.1 (e.symm.trans h), k⟩

theorem etale_eq : etale (halfSystemType B t) T = T \ pPlaces p := by rw [etale, conn_eq, above_eq]

variable (B t) in
theorem hasCochains : Zeta.HasCochains (halfSystemType B t) ∧ Zeta.HeckeUniform (halfSystemType B t) := 
  by
  have a := Zeta.hasCochains (TypesAndFrames.base_std B) (TypesAndFrames.good' B t) fun _ _ => rfl
  have b := Zeta.heckeUniform (TypesAndFrames.base_std B) (TypesAndFrames.good' B t) fun _ _ => rfl
  refine ⟨fun n => (a n).imp fun C h F _ σ l e => h F σ l ?_, fun n N x δ y => (b n N x δ y).mono fun j h F _ σ l e => h F σ l ?_⟩ <;>
    cases e <;> constructor <;> assumption

theorem Ground.isOver (h : Ground B K) (t) : (halfSystemType B t).Over K := fun _ m => ⟨h.le.1 m, h.le.2 m⟩

variable (B) in
theorem exists_isStd : ∃! z, IsStd B z := by
  have p0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨z, h⟩ := Z.exists_roots (fun n => B.ι (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n)))
    (fun n => by simpa using (Complex.isPrimitiveRoot_exp _ (pow_ne_zero n p0)).map_of_injective B.ι.injective)
    fun n => by rw [← map_pow, ← Complex.exp_nat_mul, pow_succ]; congr 2; field_simp
  refine ⟨z, h, fun y k => ?_⟩
  have : y.ζ = z.ζ := funext fun n => (algebraMap _ ℂ_[p]).injective ((k n).trans (h n).symm)
  suffices y.e = z.e by cases y; cases z; congr
  refine ContinuousMonoidHom.ext (Multiplicative.ofAdd.surjective.forall.2 fun x => ?_)
  obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).const_mul x).norm.eventually_le_const (u := 1) (by simp)).exists
  have c : Continuous fun a : ℤ_[p] => Multiplicative.ofAdd ((a : ℚ_[p]) * (1 / (p : ℚ_[p]) ^ n)) := continuous_ofAdd.comp (continuous_subtype_val.mul continuous_const)
  have e := congrFun (PadicInt.denseRange_natCast.equalizer ((map_continuous y.e).comp c) ((map_continuous z.e).comp c) (funext fun m => by
    simp only [Function.comp_apply, PadicInt.coe_natCast, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]; exact congrArg (· ^ m) (Units.ext (congrFun this n)))) ⟨_, l⟩
  rw [show x = x * p ^ n * (1 / (p : ℚ_[p]) ^ n) by simp [p0]]; exact e

theorem exists_isList {F : PField p} [FiniteDimensional ℚ_[p] F] (h : HasQuad F) : ∃ (a : ℕ) (s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p), IsList F s := open ArtinSoluble.L.Loc ArtinSoluble.L.Loc.LocalModelProperties in by
  have le : Q2 p ≤ F := unramifiedQuadratic_le_iff_hasQuad.2 h
  obtain ⟨m, b, r, hr, rank⟩ := exists_repr (IntermediateField.inclusion le)
  have h (s) : Fintype.card {σ : Emb p F // side σ = s} ≤ m + 1 := by
    simpa using (indep (V := {σ : Emb p F // side σ = s}) le (fun k => ⟨_, hr k⟩) Subtype.val_injective
      Subtype.prop).fintype_card_le_finrank
  have tot := Fintype.card_congr (Equiv.sigmaFiberEquiv fun σ : Emb p F => side σ)
  rw [Fintype.card_sigma, Fintype.sum_bool, AlgHom.card, rank, finrank_unramifiedQuadratic] at tot
  have e (s) : Fin (m + 1) ≃ {σ : Emb p F // side σ = s} :=
    (Fintype.equivFinOfCardEq (by have := h true; have := h false; cases s <;> omega)).symm
  have : ∀ σ : Emb p F, ∃ s : PadicAbsoluteGaloisGroup₂ p, s.toAlgHom.comp F.val = σ := fun σ =>
    ⟨.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _), AlgHom.ext (σ.liftNormal_commutes (Qp p))⟩
  choose s k using this
  refine ⟨_, fun b i => s (e b i), ‹_›, ?_, ?_⟩ <;> simp only [k]
  exacts [((Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight e).trans (.sigmaFiberEquiv _))).bijective, fun s i => (e s i).2]

variable (P t) in
theorem Places.exists_frame (h : Ground B K) : ∃ fr e, P.IsFrame t fr e := by
  have off : ∀ g : 𝔾 p, toAbsoluteGalois p (g : 𝔾 p ⧸ K.toSubgroup).out ∉ (halfSystemType B t).Φ ↔ B.side g = !t := fun g => by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup g
    rw [e, map_mul, (good B t).mul_mem _ _ (h.isOver t k k.2), Bool.eq_not]; exact mem_half.not
  let f (i : P.EmbeddingIndex) : (halfSystemType B t).Off K := ⟨↑(B.dec₀ (P.s i.1 (!t) i.2) * P.g i.1), (off _).2 (TypesAndFrames.side_s P h ..), by simp [conn_eq]⟩
  have bij : Function.Bijective f := by
    refine ⟨fun ⟨v, i⟩ ⟨w, j⟩ e => ?_, fun ⟨g, m, _⟩ => ?_⟩
    · have e : (↑(B.dec₀ (P.s v (!t) i) * P.g v) : 𝔾 p ⧸ K.toSubgroup) = ↑(B.dec₀ (P.s w (!t) j) * P.g w) := congrArg Subtype.val e
      obtain rfl := P.reps.inj w v _ (QuotientGroup.eq.1 e) ((TypesAndFrames.smul_place ..).trans ((TypesAndFrames.place_iff B).2 ⟨(P.s w (!t) j)⁻¹ * P.s v (!t) i, by simp [mul_assoc]⟩))
      obtain rfl : j = i := congrArg Prod.snd (@(P.list w).bij.1 (!t, j) (!t, i) ((TypesAndFrames.mk_eq P ..).1 e)); rfl
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨v, k, hk, e⟩ := P.reps.surj _ (B.place_mem g)
    obtain ⟨s, es⟩ := (TypesAndFrames.place_iff B).1 (e.symm.trans (TypesAndFrames.smul_place ..))
    obtain ⟨⟨b, i⟩, q⟩ := (P.list v).bij.2 (s.toAlgHom.comp (P.F v).val)
    have : (g : 𝔾 p ⧸ K.toSubgroup) = ↑(B.dec₀ (P.s v b i) * P.g v) := by rw [← es, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (inv_mem hk)]; exact (TypesAndFrames.mk_eq P ..).2 q
    obtain rfl : b = !t := by rwa [this, off, TypesAndFrames.side_s P h] at m
    exact ⟨⟨v, i⟩, Subtype.ext this.symm⟩
  have e := Fintype.equivFin P.EmbeddingIndex
  refine ⟨⟨_, fun i => P.g (e.symm i).1, fun i => P.s _ (!t) (e.symm i).2, fun i j m => ?_, e.symm.trans (.ofBijective f bij), fun i => by rw [← B.dec₀_eq]; rfl⟩, e,
    fun i => congrArg (P.g ·.1) (e.symm_apply_apply i), fun i => congrArg (fun i : P.EmbeddingIndex => P.s i.1 (!t) i.2) (e.symm_apply_apply i)⟩
  simp only [← B.place_eq] at m
  obtain ⟨k, m, q⟩ := m
  exact congrArg P.g (P.reps.inj _ _ k m q).symm

namespace Places.IsFrame
variable {fr : Frame (halfSystemType B t) K} {e : P.EmbeddingIndex ≃ Fin fr.n} {F : P.Form W T}

theorem isForm_iff (h : P.IsFrame t fr e) : fr.IsForm (fun g => F (g ∘ e)) ↔ P.IsForm F := by
  have mem : ∀ i g, g ∈ (fr.place (e i)).D ⊓ K.toSubgroup ↔ ∃ s : P.G i.1, B.dec (P.g i.1) s = g := fun i g => by
    rw [Frame.place, h.base, ← B.place_eq, Subgroup.mem_inf, B.mem_D]
    exact ⟨fun ⟨⟨s, e⟩, m⟩ => ⟨⟨s, (P.fld _ s).2 (e ▸ m)⟩, e⟩, fun ⟨s, e⟩ => ⟨⟨s, e⟩, e ▸ (P.loc _ s).2⟩⟩
  have all : ∀ Q : (Fin fr.n → 𝔾 p) → Prop, (∀ x : Fin fr.n → 𝔾 p, (∀ i, x i ∈ (fr.place i).D ⊓ K.toSubgroup) → Q x) ↔ ∀ x, Q (P.tup x ∘ e.symm) := fun Q =>
    ⟨fun k x => k _ (e.surjective.forall.2 fun i => (mem i _).2 ⟨x i, (congrArg (P.tup x) (e.symm_apply_apply i)).symm⟩), fun k x m => by
      choose y q using fun i => (mem i _).1 (m (e i))
      exact (e.comp_symm_eq _ (P.tup y)).2 (funext q) ▸ k y⟩
  refine Iff.trans ⟨fun k => And.intro k.1 k.2, fun k => ⟨k.1, k.2⟩⟩ (Iff.symm (Iff.trans ⟨fun k => And.intro k.1 k.2, fun k => ⟨k.1, k.2⟩⟩ (Iff.symm ?_)))
  rw [all, all]
  refine and_congr (forall_congr' fun x => e.surjective.forall.trans (forall_congr' fun i => ?_))
    (forall_congr' fun x => e.surjective.forall₂.trans (forall₂_congr fun i j => ?_))
  · let f := ((B.dec (P.g i.1)).toMonoidHom.comp (P.F i.1).fixingSubgroup.subtype).codRestrict _ fun s => (mem i _).2 ⟨s, rfl⟩
    have : CompactSpace (P.G i.1) := isCompact_iff_compactSpace.1 (P.F i.1).fixingSubgroup_isClosed.isCompact
    refine (TypesAndFrames.mem_contCocycles_ofChar_iff f (isHomeomorph_iff_continuous_bijective.2 ⟨((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _,
      fun _ _ q => Subtype.ext (B.dec_injective _ (congrArg Subtype.val q)), fun g => ((mem i _).1 g.2).imp fun _ => Subtype.ext⟩)
      ((universalChar W K.toSubgroup T).comp (Subgroup.inclusion inf_le_right)) _).trans (iff_of_eq (congrArg (· ∈ _) (funext₂ fun g _ => congrArg F (funext fun j => ?_))))
    obtain rfl | n := eq_or_ne j i
    · simp [Places.tup, f]
    · rw [Function.comp_apply, Function.update_of_ne (e.injective.ne n), Function.comp_apply, e.symm_apply_apply]; simp [Places.tup, n]
  · have : Function.Injective P.g := fun v w q => P.reps.inj v w 1 (one_mem _) (by simp [q])
    simp [h.base, this.eq_iff, Function.comp_def, e.injective.swap_apply]

theorem isXi_iff (h : P.IsFrame t fr e) : fr.IsXi (fun g => F (g ∘ e)) ↔ P.IsStrictGaloisForm 1 F := by
  have : univ (K := K) W T 1 = .ofChar (universalChar W K.toSubgroup T) := congrArg MatRep.ofChar (MonoidHom.ext fun g => mul_eq_right.2 (MonoidHom.map_one (Units.map _)))
  rw [Frame.IsXi, etale_eq, Places.IsStrictGaloisForm, this]
  exact exists_congr fun w => and_congr_right' ⟨fun k => by simpa [Function.comp_def] using TypesAndFrames.reindex e.symm k, TypesAndFrames.reindex e⟩

end Places.IsFrame

end ArtinSoluble.L.CharacterCase
