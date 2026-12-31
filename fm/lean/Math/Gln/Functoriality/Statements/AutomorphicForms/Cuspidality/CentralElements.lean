import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
section
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace TransferCuspidality.LocalUnitEmbedding
section gen
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
theorem emb_val (ι : A →ₙ+* B) (g : GL (Fin n) A) : (emb ι g).val = 1 + (g.val - 1).map ι := rfl
theorem map_emb (ι : A →ₙ+* B) (g : GL (Fin n) A) (p : B →+* C) (r : A →+* C) (h : ∀ x, p (ι x) = r x) :
    (emb ι g).val.map p = g.val.map r := by
  ext a b
  rw [emb_val]
  by_cases e : a = b
  · subst e
    simp [h, sub_eq_add_neg]
  · simp [e, h]
theorem map_emb_eq_one_of_comp_zero (ι : A →ₙ+* B) (g : GL (Fin n) A) (p : B →+* C) (h : ∀ x, p (ι x) = 0) :
    (emb ι g).val.map p = 1 := by
  ext a b
  rw [emb_val]
  by_cases e : a = b
  · subst e
    simp [h]
  · simp [e, h]
end gen
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : Pl F)
def lc : v.adicCompletion F →ₙ+* Ad F :=
  { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }
theorem jFin_eq : (finitePlaceEmbedding v : GL (Fin n) (v.adicCompletion F) →* G F n) = emb (lc v) := rfl
def pI : Ad F →+* InfiniteAdeleRing F := RingHom.fst _ _
def pF (w : Pl F) : Ad F →+* w.adicCompletion F := (RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _)
theorem ad_ext {a b : Ad F} (h : pI a = pI b) (h' : ∀ w, pF w a = pF w b) : a = b :=
  Prod.ext h (RestrictedProduct.ext _ _ h')
theorem infinitePart_localEmbedding (x) : pI (lc v x) = 0 := rfl
theorem pF_lc_self (x) : pF v (lc v x) = x :=
  RestrictedProduct.single_eq_same (fun w : Pl F => w.adicCompletionIntegers F) v x
theorem pF_lc_of_ne {w : Pl F} (h : w ≠ v) (x) : pF w (lc v x) = 0 :=
  RestrictedProduct.single_eq_of_ne' (fun w : Pl F => w.adicCompletionIntegers F) x h.symm
def om : v.adicCompletion F →* Ad F where
  toFun x := 1 + lc v (x - 1)
  map_one' := by simp
  map_mul' x y := by
    have : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by ring
    rw [this, map_add, map_add, map_mul]; ring
def iv : (v.adicCompletion F)ˣ →* (Ad F)ˣ := Units.map (om v)
theorem det_jFin (g : GL (Fin n) (v.adicCompletion F)) :
    Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v g) = iv v (Matrix.GeneralLinearGroup.det g) := by
  apply Units.ext
  show (finitePlaceEmbedding v g).val.det = om v g.val.det
  refine ad_ext ?_ fun w => ?_
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, jFin_eq, map_emb_eq_one_of_comp_zero _ _ _ (infinitePart_localEmbedding v)]
    simp [om, infinitePart_localEmbedding]
  · by_cases e : w = v
    · subst e
      rw [RingHom.map_det, RingHom.mapMatrix_apply, jFin_eq, map_emb _ _ _ (RingHom.id _) (pF_lc_self w)]
      simp [om, pF_lc_self]
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, jFin_eq, map_emb_eq_one_of_comp_zero _ _ _ (pF_lc_of_ne v e)]
      simp [om, pF_lc_of_ne v e]
end loc
section dia
variable {A : Type} [CommRing A] {n : ℕ}
theorem scalarGL_val₃ (t : Aˣ) : (blockScalarDiagonal n t : GL (Fin n) A).val = (t : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  ext a b
  by_cases e : a = b
  · subst e; simp [blockScalarDiagonal]
  · simp [blockScalarDiagonal, e]
theorem mul_scalarGL_comm (t : Aˣ) (y : GL (Fin n) A) : y * blockScalarDiagonal n t = blockScalarDiagonal n t * y := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarGL_val₃]
  simp
theorem scalarDiagonal_mul₂ (t u : Aˣ) : (blockScalarDiagonal n (t * u) : GL (Fin n) A) = blockScalarDiagonal n t * blockScalarDiagonal n u := by
  apply Units.ext
  rw [Units.val_mul, scalarGL_val₃, scalarGL_val₃, scalarGL_val₃]
  simp [smul_smul, mul_comm]
theorem scalarDiagonal_one₂ : (blockScalarDiagonal n (1 : Aˣ) : GL (Fin n) A) = 1 := by
  apply Units.ext
  rw [scalarGL_val₃]; simp
theorem det_partialDiagonal (i : ℕ) (hi : i ≤ n) (t : Aˣ) : Matrix.GeneralLinearGroup.det (blockScalarDiagonal i t : GL (Fin n) A) = t ^ i := by
  apply Units.ext
  show (blockScalarDiagonal i t : GL (Fin n) A).val.det = _
  have : (blockScalarDiagonal i t : GL (Fin n) A).val = Matrix.diagonal fun a : Fin n => if a.val < i then (t : A) else 1 := rfl
  rw [this, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have : (Finset.univ.filter fun a : Fin n => a.val < i).card = i := by
    rw [Fin.card_filter_val_lt]; omega
  rw [this]; simp
end dia
section hk
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : Pl F)
theorem finiteEmbedding_scalarDiagonal (x : (v.adicCompletion F)ˣ) : finitePlaceEmbedding v (blockScalarDiagonal n x) = (blockScalarDiagonal n (iv v x) : G F n) := by
  apply Units.ext
  rw [jFin_eq, emb_val, scalarGL_val₃, scalarGL_val₃]
  ext a b
  by_cases e : a = b
  · subst e; simp [iv, om]
  · simp [e]
theorem hecke_cen (t : GL (Fin n) (v.adicCompletion F)) (ht : ∀ y, y * t = t * y) (φ : G F n → ℂ)
    (hφ : ∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G F n) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have e : MulAction.orbit (KO v n) (t : _ ⧸ KO v n) = {(t : _ ⧸ KO v n)} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.val * t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n) = _
      rw [ht, QuotientGroup.eq]
      simp
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [hecke, e, finsum_mem_singleton]
  have : t⁻¹ * (t : _ ⧸ KO v n).out ∈ KO v n := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  obtain ⟨k, hk, e2⟩ : ∃ k ∈ KO v n, (t : _ ⧸ KO v n).out = t * k := ⟨_, this, by group⟩
  rw [e2, map_mul, ← mul_assoc, hφ k hk]
end hk
end TransferCuspidality.LocalUnitEmbedding
end
end
section
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg MeasureTheory
open scoped Classical
noncomputable section
namespace TransferCuspidality.UnitaryCharacterForms
open TransferCuspidality.LocalUnitEmbedding
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
abbrev dt {A : Type} [CommRing A] {m : ℕ} : GL (Fin m) A →* Aˣ := Matrix.GeneralLinearGroup.det
structure IsUnitaryHeckeCharacter (ψ : (Ad F)ˣ →* ℂˣ) : Prop where
  cont : Continuous fun z => (ψ z : ℂ)
  nrm : ∀ z, ‖(ψ z : ℂ)‖ = 1
  rat : ∀ γ : Fˣ, ψ (Units.map (algebraMap F (Ad F)).toMonoidHom γ) = 1
theorem continuous_adelicDet₃ : Continuous (dt : G F n →* (Ad F)ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val,
    (Continuous.matrix_det (Units.continuous_val.comp continuous_inv) :
      Continuous fun g : G F n => ((g⁻¹ : G F n) : Matrix (Fin n) (Fin n) (Ad F)).det).congr fun g => by
        show ((dt g⁻¹ : (Ad F)ˣ) : Ad F) = _
        rw [map_inv]⟩
theorem det_blockUnipotent₃ {A : Type} [CommRing A] {m i : ℕ} (x : Blk m i → A) : dt (uni x : GL (Fin m) A) = 1 := by
  apply Units.ext
  show (1 + blk x : Matrix (Fin m) (Fin m) A).det = 1
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    have : ¬ (a.val < i ∧ i ≤ a.val) := by omega
    simp [blk, this]
  · intro a b h
    have h' : b.val < a.val := h
    have e : a ≠ b := by rintro rfl; exact lt_irrefl _ h'
    have : ¬ (a.val < i ∧ i ≤ b.val) := by omega
    simp [blk, this, e]
theorem det_map_algebraMap_adele (γ : GL (Fin n) F) : dt (GeneralLinearGroup.map (algebraMap F (Ad F)) γ) =
    Units.map (algebraMap F (Ad F)).toMonoidHom (dt γ) := by
  apply Units.ext
  exact (RingHom.map_det (algebraMap F (Ad F)) γ.val).symm
def tf (φ : G F n → ℂ) (ψ : (Ad F)ˣ →* ℂˣ) (g : G F n) : ℂ := φ g * (ψ (dt g) : ℂ)
theorem isCuspForm_twist {φ : G F n → ℂ} {ψ : (Ad F)ˣ →* ℂˣ} (h : IsUnitaryHeckeCharacter ψ) (hφ : IsCuspForm φ) : IsCuspForm (tf φ ψ) where
  cont := hφ.cont.mul (h.cont.comp continuous_adelicDet₃)
  inv γ g := by
    have : ψ (dt (GeneralLinearGroup.map (algebraMap F (Ad F)) γ)) = 1 := by rw [det_map_algebraMap_adele]; exact h.rat _
    rw [tf, tf, hφ.inv, map_mul, map_mul, this, one_mul]
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    refine ⟨c * (ψ (dt (blockScalarDiagonal n z : G F n)) : ℂ), fun g => ?_⟩
    rw [tf, tf, hc, map_mul, map_mul, Units.val_mul]; ring
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => by rw [tf, norm_mul, h.nrm, mul_one]; exact hC g⟩
  cusp i h0 h1 μ _ D hD g := by
    have : ∀ x : Blk n i → Ad F, tf φ ψ (uni x * g) = φ (uni x * g) * (ψ (dt g) : ℂ) := fun x => by
      rw [tf, map_mul, det_blockUnipotent₃, one_mul]
    simp_rw [this]
    rw [integral_mul_const, hφ.cusp i h0 h1 μ D hD g, zero_mul]
  ne e := hφ.ne (funext fun g => by
    have := congrFun e g
    simpa [tf] using this)
def tF (f : Form F) {ψ : (Ad F)ˣ →* ℂˣ} (h : IsUnitaryHeckeCharacter ψ) : Form F := ⟨f.n, f.pos, tf f.φ ψ, isCuspForm_twist h f.cusp⟩
theorem esymm_mul (a : Multiset ℂ) (c : ℂ) (i : ℕ) : (a.map (c * ·)).esymm i = c ^ i * a.esymm i := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  have := (Multiset.mem_powersetCard.1 ht).2
  have e := Multiset.prod_map_mul (m := t) (f := fun _ => c) (g := fun x => x)
  simpa [this] using e
theorem esymm_star (a : Multiset ℂ) (i : ℕ) : (a.map star).esymm i = star (a.esymm i) := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  have : star ((Multiset.powersetCard i a).map Multiset.prod).sum =
      (((Multiset.powersetCard i a).map Multiset.prod).map (starRingEnd ℂ)).sum :=
    map_multiset_sum (starRingEnd ℂ) _
  rw [this, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun t _ => ?_
  exact (map_multiset_prod (starRingEnd ℂ) t).symm
variable (v : Pl F)
theorem character_det_eq_one_of_mem_KO {ψ : (Ad F)ˣ →* ℂˣ} (hu : ∀ y : (v.adicCompletionIntegers F)ˣ,
    ψ (iv v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom y)) = 1) {k} (hk : k ∈ KO v n) :
    ψ (dt (finitePlaceEmbedding v k)) = 1 := by
  obtain ⟨k0, rfl⟩ := hk
  rw [det_jFin]
  have : Matrix.GeneralLinearGroup.det (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k0) =
      Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom (dt k0) := by
    apply Units.ext
    exact (RingHom.map_det (v.adicCompletionIntegers F).subtype k0.val).symm
  rw [this]; exact hu _
theorem satake_twist₃ {φ : G F n → ℂ} {ψ : (Ad F)ˣ →* ℂˣ} {a : Multiset ℂ} {c : ℂ} (hs : Sat v φ a)
    (hu : ∀ y : (v.adicCompletionIntegers F)ˣ,
      ψ (iv v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom y)) = 1)
    (hc : ∀ ϖ, Unif v ϖ → (ψ (iv v ϖ) : ℂ) = c) : Sat v (tf φ ψ) (a.map (c * ·)) := by
  refine ⟨by simpa using hs.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [tf, tf, hs.2.1 k hk, map_mul, map_mul, character_det_eq_one_of_mem_KO v hu hk, mul_one]
  · have key : ∀ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n),
        tf φ ψ (g * finitePlaceEmbedding v h.out) = ((ψ (dt g) : ℂ) * c ^ i) * φ (g * finitePlaceEmbedding v h.out) := by
      rintro h ⟨k, hk⟩
      have e0 : h = ((k.val * blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion F)) : _ ⧸ KO v n) := hk.symm
      rw [e0]
      set t : GL (Fin n) (v.adicCompletion F) := k.val * blockScalarDiagonal i ϖ with ht
      have : t⁻¹ * (t : _ ⧸ KO v n).out ∈ KO v n := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
      obtain ⟨k', hk', e2⟩ : ∃ k' ∈ KO v n, (t : _ ⧸ KO v n).out = t * k' := ⟨_, this, by group⟩
      have e3 : ψ (dt (finitePlaceEmbedding v (t * k'))) = ψ (iv v ϖ) ^ i := by
        rw [map_mul, map_mul, map_mul, character_det_eq_one_of_mem_KO v hu hk', mul_one, ht, map_mul, map_mul, map_mul, character_det_eq_one_of_mem_KO v hu k.2, one_mul,
          det_jFin, det_partialDiagonal i (by omega), map_pow, map_pow]
      have e4 : (ψ (dt (g * finitePlaceEmbedding v (t * k'))) : ℂ) = (ψ (dt g) : ℂ) * c ^ i := by
        rw [map_mul dt g, map_mul ψ, e3, Units.val_mul, Units.val_pow_eq_pow_val, hc ϖ hϖ]
      rw [tf, e2, e4]
      ring
    rw [hecke, finsum_mem_congr rfl key, ← mul_finsum_mem]
    have := hs.2.2 ϖ hϖ i hi g
    rw [hecke] at this
    rw [this, esymm_mul, tf]
    ring
theorem star_fs {α : Type*} (s : Set α) (f : α → ℂ) : star (∑ᶠ h ∈ s, f h) = ∑ᶠ h ∈ s, star (f h) :=
  (AddEquiv.map_finsum (starAddEquiv (R := ℂ)) _).trans (finsum_congr fun _ => AddEquiv.map_finsum (starAddEquiv (R := ℂ)) _)
def cf (φ : G F n → ℂ) (g : G F n) : ℂ := star (φ g)
theorem isCuspForm_cf {φ : G F n → ℂ} (hφ : IsCuspForm φ) : IsCuspForm (cf φ) where
  cont := continuous_star.comp hφ.cont
  inv γ g := by rw [cf, cf, hφ.inv]
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨star c, fun g => by rw [cf, cf, hc, star_mul']⟩
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => by rw [cf, norm_star]; exact hC g⟩
  cusp i h0 h1 μ _ D hD g := by
    have := integral_conj (μ := μ.restrict D) (f := fun x => φ (uni x * g))
    show ∫ x in D, (starRingEnd ℂ) (φ (uni x * g)) ∂μ = 0
    rw [this, hφ.cusp i h0 h1 μ D hD g, map_zero]
  ne e := hφ.ne (funext fun g => by
    have := congrFun e g
    simpa [cf] using this)
def cF (f : Form F) : Form F := ⟨f.n, f.pos, cf f.φ, isCuspForm_cf f.cusp⟩
theorem satake_conj₂ {φ : G F n → ℂ} {a : Multiset ℂ} (hs : Sat v φ a) : Sat v (cf φ) (a.map star) := by
  refine ⟨by simpa using hs.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [cf, cf, hs.2.1 k hk]
  · have := hs.2.2 ϖ hϖ i hi g
    rw [hecke] at this
    have e : hecke v (blockScalarDiagonal i ϖ) (cf φ) g = star (hecke v (blockScalarDiagonal i ϖ) φ g) := by
      rw [hecke, hecke]
      exact (star_fs _ _).symm
    rw [e, hecke, this, esymm_star, cf]
    simp
end TransferCuspidality.UnitaryCharacterForms
end
end
section
open NumberField IsDedekindDomain Matrix Filter RamanujanSelberg Topology
open scoped Classical
noncomputable section
namespace TransferCuspidality.CentralCharacterOfForm
open TransferCuspidality.LocalUnitEmbedding TransferCuspidality.UnitaryCharacterForms
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem generalLinear_one_mul_comm {A : Type} [CommRing A] (x y : GL (Fin 1) A) : x * y = y * x := by
  apply Units.ext
  ext a b
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : b = 0 := Subsingleton.elim _ _
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp [mul_comm]
def trF : Form F := ⟨1, one_pos, fun _ => 1,
  { cont := continuous_const
    inv := fun _ _ => rfl
    cen := fun _ => ⟨1, fun _ => by simp⟩
    bdd := ⟨1, fun _ => by simp⟩
    cusp := fun i h0 h1 => by omega
    ne := fun e => one_ne_zero (congrFun e 1) }⟩
theorem esymm_card (a : Multiset ℂ) : a.esymm a.card = a.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]
theorem sat_one (v : Pl F) : Sat (n := 1) v (fun _ => 1) {1} := by
  refine ⟨by simp, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩
  rw [hecke_cen v _ (fun y => generalLinear_one_mul_comm _ _) _ (fun _ _ _ => rfl)]
  interval_cases i
  · simp [Multiset.esymm]
  · have := esymm_card ({1} : Multiset ℂ)
    simpa using this.symm
theorem sat_tr (v : Pl F) : Sat v (trF (F := F)).φ {1} := sat_one v
theorem map_scalarDiagonal₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : Aˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal n t : GL (Fin n) A) = blockScalarDiagonal n (Units.map f.toMonoidHom t) := by
  apply Units.ext
  rw [scalarGL_val₃]
  show (blockScalarDiagonal n t : GL (Fin n) A).val.map f = _
  rw [scalarGL_val₃]
  ext a b
  by_cases e : a = b
  · subst e; simp
  · simp [e]
theorem scalarDiagonal_inv {A : Type} [CommRing A] (t : Aˣ) : (blockScalarDiagonal n t : GL (Fin n) A)⁻¹ = blockScalarDiagonal n t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← scalarDiagonal_mul₂, mul_inv_cancel, scalarDiagonal_one₂]
theorem continuous_scalarDiagonal₂ : Continuous fun z : (Ad F)ˣ => (blockScalarDiagonal n z : G F n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ fun z : (Ad F)ˣ => (blockScalarDiagonal n z : G F n)) = fun z : (Ad F)ˣ => (z : Ad F) • (1 : Matrix (Fin n) (Fin n) (Ad F)) :=
      funext fun z => scalarGL_val₃ z
    rw [this]
    exact Units.continuous_val.smul continuous_const
  · have : (fun z : (Ad F)ˣ => (((blockScalarDiagonal n z : G F n)⁻¹ : G F n) : Matrix (Fin n) (Fin n) (Ad F))) =
        fun z => ((z⁻¹ : (Ad F)ˣ) : Ad F) • (1 : Matrix (Fin n) (Fin n) (Ad F)) :=
      funext fun z => by rw [scalarDiagonal_inv, scalarGL_val₃]
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).smul continuous_const
theorem ex_cc (f : Form F) : ∃ ω : (Ad F)ˣ →* ℂˣ, IsUnitaryHeckeCharacter ω ∧ ∀ z g, f.φ (blockScalarDiagonal f.n z * g) = (ω z : ℂ) * f.φ g := by
  obtain ⟨g0, h0⟩ : ∃ g0, f.φ g0 ≠ 0 := by
    by_contra! h
    exact f.cusp.ne (funext h)
  choose c hc using f.cusp.cen
  have c1 : c 1 = 1 := by
    have := hc 1 g0
    rw [scalarDiagonal_one₂, one_mul] at this
    exact mul_right_cancel₀ h0 (by rw [one_mul]; exact this.symm)
  have cm : ∀ z w, c (z * w) = c z * c w := fun z w => by
    have := hc (z * w) g0
    rw [scalarDiagonal_mul₂, mul_assoc, hc z, hc w] at this
    exact mul_right_cancel₀ h0 (by rw [mul_assoc]; exact this.symm)
  let m : (Ad F)ˣ →* ℂ := ⟨⟨c, c1⟩, cm⟩
  have mc : ∀ z, m z = c z := fun _ => rfl
  have le : ∀ z, ‖c z‖ ≤ 1 := fun z => by
    by_contra! h
    obtain ⟨C, hC⟩ := f.cusp.bdd
    have pw : ∀ k : ℕ, ‖c z‖ ^ k * ‖f.φ g0‖ ≤ C := fun k => by
      have := hC (blockScalarDiagonal f.n (z ^ k) * g0)
      rwa [hc, norm_mul, ← mc, map_pow, norm_pow, mc] at this
    have t := (tendsto_pow_atTop_atTop_of_one_lt h).atTop_mul_const (norm_pos_iff.2 h0)
    obtain ⟨k, hk⟩ := (t.eventually_gt_atTop C).exists
    exact absurd (pw k) (not_le.2 hk)
  have nr : ∀ z, ‖c z‖ = 1 := fun z => by
    refine le_antisymm (le z) ?_
    have e : ‖c z‖ * ‖c z⁻¹‖ = 1 := by
      rw [← norm_mul, ← cm, mul_inv_cancel, c1, norm_one]
    nlinarith [norm_nonneg (c z), le z⁻¹]
  refine ⟨m.toHomUnits, ⟨?_, fun z => nr z, fun γ => ?_⟩, fun z g => hc z g⟩
  · have : (fun z => (m.toHomUnits z : ℂ)) = fun z => f.φ (blockScalarDiagonal f.n z * g0) / f.φ g0 := funext fun z => by
      rw [hc, mul_div_assoc, div_self h0, mul_one]; rfl
    rw [this]
    exact (f.cusp.cont.comp (continuous_scalarDiagonal₂.mul continuous_const)).div_const _
  · apply Units.ext
    show c _ = 1
    have := hc (Units.map (algebraMap F (Ad F)).toMonoidHom γ) g0
    rw [← map_scalarDiagonal₂, f.cusp.inv] at this
    exact mul_right_cancel₀ h0 (by rw [one_mul]; exact this.symm)
theorem cc_loc (v : Pl F) {φ : G F n → ℂ} {ω : (Ad F)ˣ →* ℂˣ} (hω : ∀ z g, φ (blockScalarDiagonal n z * g) = (ω z : ℂ) * φ g) (h0 : φ ≠ 0)
    {a : Multiset ℂ} (hs : Sat v φ a) :
    (∀ y : (v.adicCompletionIntegers F)ˣ, ω (iv v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom y)) = 1) ∧
      ∀ ϖ, Unif v ϖ → (ω (iv v ϖ) : ℂ) = a.prod := by
  obtain ⟨g0, h1⟩ : ∃ g0, φ g0 ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  refine ⟨fun y => ?_, fun ϖ hϖ => ?_⟩
  · have := hs.2.1 (blockScalarDiagonal n (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom y)) ⟨blockScalarDiagonal n y, map_scalarDiagonal₂ _ _⟩ g0
    rw [finiteEmbedding_scalarDiagonal, mul_scalarGL_comm, hω] at this
    apply Units.ext
    exact mul_right_cancel₀ h1 (by rw [Units.val_one, one_mul]; exact this)
  · have := hs.2.2 ϖ hϖ n le_rfl g0
    rw [hecke_cen v _ (fun y => mul_scalarGL_comm ϖ y) φ hs.2.1, finiteEmbedding_scalarDiagonal, mul_scalarGL_comm, hω, ← hs.1, esymm_card, hs.1, Nat.sub_self] at this
    exact mul_right_cancel₀ h1 (by simpa using this)
theorem ex_unif (v : Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨x, hx⟩ := v.valuation_exists_uniformizer F
  have e : Valued.v (x : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hx]
  have ne : (x : v.adicCompletion F) ≠ 0 := fun z => by
    rw [z, map_zero] at e
    exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ ne, e⟩
end TransferCuspidality.CentralCharacterOfForm
end
end
