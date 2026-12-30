import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinAllFields.BaseChange₃.LocalLines
open ArtinSoluble Module
open ArtinSoluble.Tate hiding cup

theorem lagrangian {k W C : Type} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C] [FiniteDimensional k W]
    [FiniteDimensional k C] (B : LinearMap.BilinForm k W) (hB : B.Nondegenerate) (f : C →ₗ[k] W) (h : B.orthogonal f.range = f.range)
    (L : Submodule k W) (hL : 2 * finrank k L ≤ finrank k W) : finrank k (L.comap f) ≤ finrank k ((B.orthogonal L).comap f) := by
  have := finrank_comap f L
  have := finrank_comap f (B.orthogonal L)
  have := Submodule.finrank_sup_add_finrank_inf_eq f.range (B.orthogonal L)
  have := Submodule.finrank_mono (le_inf ((B.orthogonal_le (le_sup_left (a := f.range) (b := L))).trans h.le) (B.orthogonal_le le_sup_right))
  have := B.finrank_orthogonal hB L
  have := B.finrank_orthogonal hB (f.range ⊔ L)
  have := B.finrank_orthogonal hB f.range
  rw [h] at this
  omega

theorem exists_orth {k I C : Type} {W : I → Type} [Field k] [Fintype I] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [AddCommGroup C] [Module k C]
    [∀ i, FiniteDimensional k (W i)] [FiniteDimensional k C] (B : ∀ i, LinearMap.BilinForm k (W i)) (hB : ∀ i, (B i).Nondegenerate)
    (f : ∀ i, C →ₗ[k] W i) (h : ∀ x : ∀ i, W i, (∀ c, ∑ i, B i (f i c) (x i) = 0) ↔ ∃ c, (f · c) = x) (L : ∀ i, Submodule k (W i))
    (hL : 2 * ∑ i, finrank k (L i) ≤ ∑ i, finrank k (W i)) {a b : C} (ha : ∀ i, f i a ∈ L i) (hb : ∀ i, f i b ∈ L i) (ne : b ∉ k ∙ a) :
    ∃ c ∉ k ∙ a, ∀ i, ∀ x ∈ L i, B i x (f i c) = 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : LinearMap.BilinForm k (∀ i, W i), ∀ x y, D x y = ∑ i, B i (x i) (y i) :=
    ⟨∑ i, (B i).compl₁₂ (.proj i) (.proj i), by simp⟩
  let M := (LinearMap.piMap fun i => (L i).subtype).range
  have hM (x : ∀ i, W i) (h : ∀ i, x i ∈ L i) : x ∈ M := ⟨fun i => ⟨_, h i⟩, rfl⟩
  have le := lagrangian D (.ofSeparatingLeft fun x e => funext fun i => (hB i).1 _ fun y => by
      have := e (Pi.single i y)
      rwa [hD, Fintype.sum_eq_single i fun j n => by simp [n], Pi.single_eq_same] at this)
    (.pi f) (Submodule.ext fun x => Iff.trans (by simp [LinearMap.BilinForm.mem_orthogonal_iff, hD]) (h x)) M (by
      have : finrank k M ≤ _ := LinearMap.finrank_range_le _
      rw [finrank_pi_fintype] at this ⊢; omega)
  have lt : k ∙ a < M.comap (.pi f) := SetLike.lt_iff_le_and_exists.2 ⟨(Submodule.span_singleton_le_iff_mem _ _).2 (hM _ ha), b, hM _ hb, ne⟩
  obtain ⟨c, m, n⟩ := SetLike.not_le_iff_exists.1 fun e => ((Submodule.finrank_lt_finrank_of_lt lt).trans_le le).not_ge (Submodule.finrank_mono e)
  refine ⟨c, n, fun i x e => ?_⟩
  have : D _ _ = 0 := m _ (hM (Pi.single i x) fun j => by rcases eq_or_ne j i with rfl | n <;> [simpa; simp [n]])
  rwa [hD, Fintype.sum_eq_single i fun j n => by simp [n], Pi.single_eq_same] at this

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {w : Place p} {a b : F.G → ZMod p}
local instance instIsCNLZMod : CA.IsCNL (ZMod p) := {}

variable (F w) in
def LocalContinuousHom (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] : Submodule A (Loc F.G w → A) where
  carrier := {x | (∀ g h, x (g * h) = x g + x h) ∧ Continuous x}
  zero_mem' := ⟨by simp, continuous_const⟩
  add_mem' a b := ⟨fun g h => by simp only [Pi.add_apply, a.1, b.1]; ring, a.2.add b.2⟩
  smul_mem' c _ a := ⟨fun g h => by simp [a.1, mul_add], a.2.const_smul c⟩

theorem continuous_toK : Continuous (toK (K := F.G) (w := w)) := continuous_inclusion (inf_le_right : w.D ⊓ F.G ≤ _)

variable (w) in
def rs : S.homs (ZMod p) →ₗ[ZMod p] LocalContinuousHom F w (ZMod p) :=
  ⟨⟨fun a => ⟨loc w a.1, fun g h => a.2.1 (toK g) (toK h), (S.mem_homs_zmod.1 a.2).2.1.comp continuous_toK⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem killed (X : Type) [AddCommGroup X] [Module (ZMod p) X] : Killed (ZMod p) X 1 := by
  simp [Killed, IsLocalRing.ringJacobson_eq_maximalIdeal]

theorem cocycle_iff {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {J} {x : G → ZMod p} :
    IsContCocycle (ZMod p) (MatRep.lin (1 : MatRep G Unit (ZMod p))) J (fun g _ => x g) ↔
      (∀ g h, x (g * h) = x g + x h) ∧ Continuous x ∧ ∀ g ∈ J, x g = 0 :=
  ⟨fun c => ⟨fun g h => by simpa using congrFun (c.mul g h) (), ((c.cont.apply ()).isLocallyConstant (killed _)).continuous,
    fun g m => congrFun (c.unr g m) ()⟩, fun c => ⟨fun g h => by ext; simp [c.1],
      .pi fun _ => .of_isLocallyConstant ((IsLocallyConstant.iff_continuous _).2 c.2.1), fun g m => funext fun _ => c.2.2 g m⟩⟩

theorem homs_iff : a ∈ S.homs (ZMod p) ↔ (fun g _ => a g) ∈ MatRep.cocycles (ZMod p) (1 : MatRep F.G Unit (ZMod p)) S.set :=
  S.mem_homs_zmod.trans <| .trans (and_congr .rfl (and_congr .rfl ⟨fun h g ⟨w, n, m⟩ => h w n g m, fun h w n g m => h g ⟨w, n, m⟩⟩))
    (cocycle_iff (J := inertiaOff F.G S.set)).symm

variable (F) in
theorem tate_one : MatRep.tate (ZMod p) (1 : MatRep F.G Unit (ZMod p)) = 1 :=
  (MatRep.tate_eq_dual (by simp) F.mu).trans (MonoidHom.ext fun _ => by simp)

variable (F w)
theorem isTate : IsTate (ZMod p) (1 : MatRep (Loc F.G w) Unit (ZMod p)) 1 := ⟨by simp, .one, 
  (MatRep.tate_eq_dual (K := w.D ⊓ F.G) (by simp) fun g m => F.mu g m.2).trans (MonoidHom.ext fun _ => by simp)⟩

def toZ : LocalContinuousHom F w (ZMod p) ≃ₗ[ZMod p] contCocycles (ZMod p) (MatRep.lin (1 : MatRep (Loc F.G w) Unit (ZMod p))) ∅ where
  toFun x := ⟨fun g _ => x.1 g, cocycle_iff.2 ⟨x.2.1, x.2.2, nofun⟩⟩
  invFun x := ⟨(x.1 · ()), ((cocycle_iff (x := (x.1 · ()))).1 x.2).imp_right And.left⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional (ZMod p) (LocalContinuousHom F w (ZMod p)) := have := ((isTate F w).finrank_contCocycles (K := F.K)).1; .equiv (toZ F w).symm

theorem finrank_Lc : finrank (ZMod p) (LocalContinuousHom F w (ZMod p)) = Dual.pDeg F.G w + 2 := by
  rw [(toZ F w).finrank_eq, ((isTate F w).finrank_contCocycles (K := F.K)).2,
    show (MatRep.lin (1 : MatRep (Loc F.G w) Unit (ZMod p))).invariants = ⊤ from eq_top_iff.2 fun x _ g => by simp]
  simp; ring

def form : LinearMap.BilinForm (ZMod p) (LocalContinuousHom F w (ZMod p)) :=
  ((isTate F w).form (K := F.K) (ZMod p)).compl₁₂ (toZ F w).toLinearMap (toZ F w).toLinearMap

variable {F w} {x y l : LocalContinuousHom F w (ZMod p)}
theorem form_apply (x y) : form F w x y = pair (ZMod p) (fun g (_ : Unit) => x.1 g) fun g _ => y.1 g := rfl
theorem form_flip (x y) : form F w y x = -form F w x y := (isTate F w).pair_flip (K := F.K) (toZ F w x).2 (toZ F w y).2
theorem form_alt : (form F w).IsAlt := fun x =>
  (Ring.eq_self_iff_eq_zero_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; exact F.odd)).1 (form_flip x x).symm

theorem form_nondeg : (form F w).Nondegenerate := .ofSeparatingLeft fun x h => by
  obtain ⟨m, e⟩ := (isTate F w).mem_range_cobd (K := F.K) (toZ F w x).2 fun y m => h ((toZ F w).symm ⟨y, m⟩)
  exact (toZ F w).map_eq_zero_iff.1 (Subtype.ext (e.symm.trans (by ext; simp)))

theorem form_eq_cup (ha : loc w a = x.1) (hb : loc w b = y.1) : form F w x y = cup w a b := by
  refine (((isTate F w).isC2_cup (toZ F w x).2 (toZ F w y).2).hasInv _ .id 1 (killed _)).symm.trans (Dual.inv_congr (K := F.K) fun g h mg mh => ?_)
  have e {g : F.G} (m : ↑g ∈ w.D) : toK (toD g : Loc F.G w) = g := Subtype.ext (coe_toD m)
  change ∑ _ : Unit, (y.1 (toD g * toD h) - y.1 (toD g)) * x.1 (toD g) = a g * (b (g * h) - b g)
  simp only [← ha, ← hb, loc, map_mul, e mg, e mh]
  simp [mul_comm]

theorem sum_form (a b : S.homs (ZMod p)) : ∑ v ∈ S.primes, form F v.place (rs _ a) (rs _ b) = 0 := by
  rw [← Finset.sum_coe_sort]
  simp only [form_apply]
  exact sum_pair (K := F.K) (A := ZMod p) (ρ := (1 : MatRep F.G Unit (ZMod p))) (v := fun v : S.primes => v.1.place)
    (h := fun g _ => a.1 g) (h' := fun g _ => b.1 g) (E.complex.mono F.le) S.isLevel (Gal.isReps S) (.one (by simp)) (homs_iff.1 a.2)
    (by rw [tate_one F]; exact homs_iff.1 b.2)

theorem orth_iff (x : ∀ v : S.primes, LocalContinuousHom F v.1.place (ZMod p)) :
    (∀ c : S.homs (ZMod p), ∑ v : S.primes, form F v.1.place (rs _ c) (x v) = 0) ↔ ∃ c : S.homs (ZMod p), (fun v : S.primes => rs v.1.place c) = x := by
  refine ⟨fun H => ?_, by rintro ⟨b, rfl⟩ a; rw [← sum_form a b, ← Finset.sum_coe_sort S.primes]⟩
  obtain ⟨h, m, e⟩ := exists_global (K := F.K) (A := ZMod p) (ρ := (1 : MatRep F.G Unit (ZMod p))) (E.complex.mono F.le) S.isLevel (Gal.isReps S)
    (.one (by simp)) (fun v => toZ F _ (x v)) fun y m => by
      rw [tate_one F] at m
      have := H ⟨(y · ()), homs_iff.2 m⟩
      simp only [form_flip (x _), Finset.sum_neg_distrib, neg_eq_zero] at this
      exact this
  refine ⟨⟨(h · ()), homs_iff.2 m⟩, funext fun v => Subtype.ext (funext fun g => ?_)⟩
  obtain ⟨u, e⟩ := e v
  exact (sub_eq_zero.1 ((congrFun₂ e g ()).symm.trans (by simp))).symm

attribute [irreducible] form

theorem mem_orth : x ∈ (form F w).orthogonal (ZMod p ∙ l) ↔ form F w x l = 0 := by
  rw [LinearMap.BilinForm.orthogonal_span_singleton_eq_toLin_ker, form_flip, neg_eq_zero]; rfl

theorem finrank_orth (h : l ≠ 0) : finrank (ZMod p) ((form F w).orthogonal (ZMod p ∙ l)) = Dual.pDeg F.G w + 1 := by
  rw [LinearMap.BilinForm.finrank_orthogonal form_nondeg, finrank_span_singleton h, finrank_Lc]; rfl

theorem mem_of_tame (hw : w ∉ pPlaces p) (h : l ≠ 0) (e : form F w l x = 0) : x ∈ ZMod p ∙ l := by
  rw [Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_orth.2 (form_alt l)))
    (by rw [finrank_orth h, finrank_span_singleton h, Dual.pDeg, if_neg hw]), mem_orth, form_flip, e, neg_zero]

open Classical in
def cond (l : LocalContinuousHom F w (ZMod p)) : Submodule (ZMod p) (LocalContinuousHom F w (ZMod p)) := if w ∈ E.P then (form F w).orthogonal (ZMod p ∙ l) else ZMod p ∙ l

theorem cond_pos (h : w ∈ E.P) : cond l = (form F w).orthogonal (ZMod p ∙ l) := if_pos h
theorem cond_neg (h : w ∉ E.P) : cond l = ZMod p ∙ l := if_neg h
theorem self_mem_cond : l ∈ cond l := by
  unfold cond; split_ifs; exacts [mem_orth.2 (form_alt l), Submodule.mem_span_singleton_self l]
theorem mem_of_cond (h : w ∈ E.P) (e : ∀ x ∈ cond l, form F w x y = 0) : y ∈ ZMod p ∙ l := by
  rw [← LinearMap.BilinForm.orthogonal_orthogonal form_nondeg form_alt.isRefl (ZMod p ∙ l), ← cond_pos h]; exact e

theorem exists_dual (l : ∀ v : F.Prime, LocalContinuousHom F v.place (ZMod p)) (hl : ∀ v, l v ≠ 0) {a b : S.homs (ZMod p)}
    (ha : ∀ v ∈ S.primes, rs _ a ∈ cond (l v)) (hb : ∀ v ∈ S.primes, rs _ b ∈ cond (l v)) (ne : b ∉ ZMod p ∙ a) :
    ∃ c ∉ ZMod p ∙ a, ∀ v : S.primes, ∀ x ∈ cond (l v), form F v.1.place x (rs _ c) = 0 := by
  refine exists_orth (fun v : S.primes => form F v.1.place) (fun _ => form_nondeg) (fun v => rs v.1.place) orth_iff (fun v => cond (l v)) ?_
    (fun v => ha v v.2) (fun v => hb v v.2) ne
  have e (v) : finrank (ZMod p) (cond (l v)) = (if Gal.up v = true then v.place.locDeg F.G else 0) + 1 := by
    by_cases h : v.place ∈ E.P
    · rw [cond_pos h, finrank_orth (hl v)]; simp [Gal.up, Dual.pDeg, h, E.P_subset h]
    · rw [cond_neg h, finrank_span_singleton (hl v)]; simp [Gal.up, h]
  have : ∑ v ∈ S.primes, (if Gal.up v = true then v.place.locDeg F.G else 0) = F.d := by
    rw [← Finset.sum_filter, ← Gal.sum_locDeg F true]
    congr 1; ext v
    simp only [Finset.mem_filter]
    refine and_congr_left fun h => ?_
    have : Gal.Wild v := E.P_subset (by simpa [Gal.up] using h)
    exact iff_of_true (this.mem _) (this.mem _)
  rw [← Finset.sum_coe_sort] at this
  simp only [e, finrank_Lc, Finset.sum_add_distrib, this]
  rw [Selmer.sum_pDeg_level (K := F.K) S.isLevel (Gal.isReps S), Gal.index_eq F]
  simp; omega

end ArtinAllFields.BaseChange₃.LocalLines
