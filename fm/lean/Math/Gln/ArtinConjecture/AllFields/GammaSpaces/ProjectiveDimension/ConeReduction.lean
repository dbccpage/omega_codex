import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
open FiniteProjectiveDimension₂

variable {A B : Type 1} [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B] {K L N : ChainComplex A ℕ} {f : K ⟶ L}

lemma exists_acyclic (K : ChainComplex A ℕ) : ∃ (C : ChainComplex A ℕ) (i : K ⟶ C), Mono i ∧ C.Acyclic := by
  refine ⟨homotopyCofiber (𝟙 K), homotopyCofiber.inr _, mono_of_mono_f _ fun n => mono_of_mono_fac (homotopyCofiber.inrX_sndX (𝟙 K) n),
    fun n => ?_⟩
  have r (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
  have key {T : A} (x : T ⟶ homotopyCofiber.X (𝟙 K) n) (hx : x ≫ homotopyCofiber.d (𝟙 K) n (n - 1) = 0) :
      x = (x ≫ homotopyCofiber.sndX (𝟙 K) n ≫ homotopyCofiber.inlX (𝟙 K) n (n + 1) (r n)) ≫ homotopyCofiber.d (𝟙 K) (n + 1) n := by
    rcases n with _ | n
    · apply homotopyCofiber.ext_to_X' (𝟙 K) 0 (by simp)
      simp [homotopyCofiber.d_sndX (𝟙 K) _ _ (r 0)]
    · apply homotopyCofiber.ext_to_X (𝟙 K) _ _ (r n)
      · have := (show x ≫ homotopyCofiber.d (𝟙 K) (n + 1) n = 0 from hx) =≫ homotopyCofiber.sndX (𝟙 K) n
        simpa [homotopyCofiber.d_sndX (𝟙 K) _ _ (r n), homotopyCofiber.d_fstX (𝟙 K) _ _ _ (r (n + 1)) (r n), eq_neg_iff_add_eq_zero] using this
      · simp [homotopyCofiber.d_sndX (𝟙 K) _ _ (r (n + 1))]
  rw [exactAt_iff' _ (n + 1) n (n - 1) (by simp) (by cases n <;> simp), ShortComplex.exact_iff_exact_up_to_refinements]
  exact fun T x hx => ⟨T, 𝟙 _, inferInstance, _, (Category.id_comp _).trans (key x hx)⟩

lemma shortExact_fst (L C : ChainComplex A ℕ) : (ShortComplex.mk (biprod.inr : C ⟶ L ⊞ C) biprod.fst biprod.inr_fst).ShortExact :=
  ShortComplex.Splitting.shortExact ⟨biprod.snd, biprod.inl, biprod.inr_snd, biprod.inl_fst, (add_comm _ _).trans biprod.total⟩

lemma shortExact_coker {X Y : A} (i : X ⟶ Y) [Mono i] : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
  .mk' (ShortComplex.exact_cokernel i) ‹_› (inferInstanceAs (Epi (cokernel.π i)))

lemma shortExact_ker {X Y : A} (g : X ⟶ Y) [Epi g] : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
  .mk' (ShortComplex.exact_kernel g) (inferInstanceAs (Mono (kernel.ι g))) ‹_›

lemma quasiIso_fst (L : ChainComplex A ℕ) {C : ChainComplex A ℕ} (h : C.Acyclic) : QuasiIso (biprod.fst : L ⊞ C ⟶ L) :=
  (quasiIso_g_iff (shortExact_fst L C)).2 fun n => (h n).isZero_homology

theorem exists_isCone (f : K ⟶ L) : ∃ N, IsCone f N := by
  obtain ⟨C, i, _, h⟩ := exists_acyclic K
  exact ⟨_, _, biprod.lift f i, biprod.fst, _, _, biprod.lift_fst _ _, quasiIso_fst L h, shortExact_coker _⟩

lemma cone_exactAt_iff (h : IsCone f N) (n : ℕ) : N.ExactAt n ↔ Epi (homologyMap f n) ∧ ∀ m, m + 1 = n → Mono (homologyMap f m) := by
  obtain ⟨L', i, q, π, w, rfl, _, hS⟩ := h
  simp only [homologyMap_comp, epi_comp_iff_of_isIso, mono_comp_iff_of_mono]
  exact ⟨fun h => ⟨(hS.homology_exact₂ n).epi_f (h.isZero_homology.eq_of_tgt _ _),
    fun m e => (hS.homology_exact₁ n m e).mono_g (h.isZero_homology.eq_of_src _ _)⟩, fun h => hS.exactAt_X₃ n h.1 h.2⟩

lemma cone_exactAt (h : IsCone f N) (n : ℕ) (_ : QuasiIsoAt f n) (h' : ∀ m, m + 1 = n → QuasiIsoAt f m) : N.ExactAt n :=
  (cone_exactAt_iff h n).2 ⟨inferInstance, fun m e => have := h' m e; inferInstance⟩

lemma cone_quasiIsoAt (h : IsCone f N) (n : ℕ) (h0 : N.ExactAt n) (h1 : N.ExactAt (n + 1)) : QuasiIsoAt f n :=
  have := ((cone_exactAt_iff h _).1 h0).1
  have := ((cone_exactAt_iff h _).1 h1).2 n rfl
  (quasiIsoAt_iff_isIso_homologyMap _ _).2 (isIso_of_mono_of_epi _)

structure Good (Φ : ChainComplex A ℕ ⥤ ChainComplex B ℕ) [Φ.PreservesZeroMorphisms] : Prop where
  exact {S : ShortComplex (ChainComplex A ℕ)} : S.ShortExact → (S.map Φ).ShortExact
  acyclic {K : ChainComplex A ℕ} : K.Acyclic → (Φ.obj K).Acyclic

section
variable {Φ : ChainComplex A ℕ ⥤ ChainComplex B ℕ} [Φ.PreservesZeroMorphisms] (G : Good Φ)
include G

lemma Good.quasiIso (hf : QuasiIso f) : QuasiIso (Φ.map f) := by
  obtain ⟨C, i, _, h⟩ := exists_acyclic K
  have := quasiIso_fst L h
  rw [← biprod.lift_fst f i] at hf ⊢
  have hS := shortExact_coker (biprod.lift f i)
  have h1 := (quasiIso_f_iff hS).1 (quasiIso_of_comp_right (biprod.lift f i) biprod.fst)
  have : QuasiIso (Φ.map (biprod.lift f i)) :=
    (quasiIso_f_iff (G.exact hS)).2 fun n => (G.acyclic (fun n => (exactAt_iff_isZero_homology _ _).2 (h1 n)) n).isZero_homology
  have : QuasiIso (Φ.map (biprod.fst : L ⊞ C ⟶ L)) :=
    (quasiIso_g_iff (G.exact (shortExact_fst L C))).2 fun n => (G.acyclic h n).isZero_homology
  rw [Φ.map_comp]
  infer_instance

lemma Good.isCone (h : IsCone f N) : IsCone (Φ.map f) (Φ.obj N) := by
  obtain ⟨L', i, q, π, w, rfl, hq, hS⟩ := h
  exact ⟨_, Φ.map i, Φ.map q, Φ.map π, _, (Φ.map_comp _ _).symm, G.quasiIso hq, G.exact hS⟩
end

lemma good_map (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] : Good (F.mapHomologicalComplex (.down ℕ)) where
  exact h := shortExact_of_degreewise_shortExact _ fun i => (h.map_of_exact (eval _ _ i)).map_of_exact F
  acyclic h n := ShortComplex.Exact.map (h n) F

lemma cone_exactAt_congr (h : IsCone f N) (n : ℕ) (h0 : K.ExactAt n) (h1 : K.ExactAt (n + 1)) : L.ExactAt (n + 1) ↔ N.ExactAt (n + 1) := by
  rw [cone_exactAt_iff h, exactAt_iff_isZero_homology]
  refine ⟨fun z => ⟨z.epi _, fun m e => ?_⟩, fun ⟨_, _⟩ => h1.isZero_homology.of_epi (homologyMap f (n + 1))⟩
  obtain rfl : m = n := by omega
  exact h0.isZero_homology.mono _

abbrev sing (n : ℕ) (Z : A) : ChainComplex A ℕ := (single A (.down ℕ) n).obj Z

def toSing (K : ChainComplex A ℕ) (n : ℕ) : K ⟶ sing n (K.opcycles n) := mkHomToSingle (K.pOpcycles n) (by simp)

instance (K : ChainComplex A ℕ) (n : ℕ) : IsIso (opcyclesMap (toSing K n) n) := by
  have : opcyclesMap (toSing K n) n = (singleObjOpcyclesSelfIso _ n _).hom := by
    rw [← cancel_epi (K.pOpcycles n), p_opcyclesMap, toSing, mkHomToSingle_f, singleObjOpcyclesSelfIso_hom, Category.assoc]
  rw [this]; infer_instance

instance (K : ChainComplex A ℕ) (n : ℕ) : Mono (homologyMap (toSing K n) n) := mono_of_mono_fac (homologyι_naturality _ n)

inductive Red (b a : ℕ) (Z : A) : ChainComplex A ℕ → Prop where
  | base : Red b a Z (sing a Z)
  | left {K L : ChainComplex A ℕ} (f : K ⟶ L) : QuasiIso f → Red b a Z L → Red b a Z K
  | right {K L : ChainComplex A ℕ} (f : K ⟶ L) : QuasiIso f → Red b a Z K → Red b a Z L
  | step {K L N : ChainComplex A ℕ} (j : ℕ) (P : A) (e : K ≅ sing j P) (f : K ⟶ L) : b ≤ j → j < a → Projective P → IsCone f N → Red b a Z N → Red b a Z L

lemma exists_red_self (b a : ℕ) (K : ChainComplex A ℕ) (h : ∀ n ≠ a, K.ExactAt n) : ∃ Z, Red b a Z K := by
  obtain ⟨L, f, hf, hL⟩ : ∃ (L : ChainComplex A ℕ) (f : L ⟶ K), QuasiIso f ∧ ∀ n < a, IsZero (L.X n) := by
    let e := ComplexShape.Embedding.mk' (.down ℕ) (.down ℕ) (· + a) (add_left_injective a) (by intro i j; simp; omega)
    have : e.IsRelIff := by unfold e; infer_instance
    have : e.IsTruncLE := { mem_prev := fun {i j} (h : j + a + 1 = i) => ⟨j + 1, show j + 1 + a = i by omega⟩ }
    exact ⟨_, K.ιTruncLE e, (quasiIso_ιTruncLE_iff_isSupported K e).2 ⟨fun n hn => h n fun e => hn 0 (show 0 + a = n by omega)⟩,
      fun n hn => isZero_X_of_isStrictlySupported _ e n fun i => show i + a ≠ n by omega⟩
  refine ⟨_, .right f hf (.left (toSing L a) ⟨fun n => ?_⟩ .base)⟩
  by_cases hn : n = a
  · subst hn
    have hd (m) : L.d n m = 0 := if e : m + 1 = n then (hL m (by omega)).eq_of_tgt _ _ else L.shape _ _ e
    have := L.isIso_homologyι n _ rfl (hd _)
    have := (sing n (L.opcycles n)).isIso_homologyι n _ rfl rfl
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).2 (IsIso.of_isIso_fac_right (homologyι_naturality _ n))
  · exact (quasiIsoAt_iff_exactAt' _ n (exactAt_single_obj _ _ _ _ hn)).2 ((exactAt_iff_of_quasiIsoAt f n).2 (h n hn))

theorem exists_red [EnoughProjectives A] {b a : ℕ} (hab : b ≤ a) (K : ChainComplex A ℕ) (hb : ∀ n < b, K.ExactAt n)
    (ha : ∀ n, a < n → K.ExactAt n) : ∃ Z, Red b a Z K := by
  suffices ∀ m j, b ≤ j → j + m = a → ∀ K : ChainComplex A ℕ, (∀ n, n < j ∨ a < n → K.ExactAt n) → ∃ Z, Red b a Z K from
    this (a - b) b le_rfl (by omega) K fun n h => h.elim (hb n) (ha n)
  intro m
  induction m with
  | zero => exact fun j _ e K h => exists_red_self b a K fun n hn => h n (by omega)
  | succ m ih =>
    intro j hj e K h
    let f : sing j _ ⟶ K := mkHomFromSingle (Projective.π (K.cycles j) ≫ K.iCycles j) (by simp)
    have : Epi (cyclesMap f j) := by
      rw [show cyclesMap f j = (singleObjCyclesSelfIso _ j _).hom ≫ Projective.π _ by
        simp [← cancel_mono (K.iCycles j), f, singleObjCyclesSelfIso_hom]]
      infer_instance
    have hf : Epi (homologyMap f j) := epi_of_epi_fac (homologyπ_naturality f j)
    obtain ⟨N, hN⟩ := exists_isCone f
    obtain ⟨Z, hZ⟩ := ih (j + 1) (by omega) (by omega) N fun n hn => (cone_exactAt_iff hN n).2
      ⟨if e : n = j then by subst e; exact hf else (h n (by omega)).isZero_homology.epi _,
        fun l hl => (exactAt_single_obj _ _ _ l (by omega)).isZero_homology.mono _⟩
    exact ⟨Z, .step j _ (Iso.refl _) f hj (by omega) inferInstance hN hZ⟩

lemma Red.map {b a : ℕ} {Z : A} (h : Red b a Z K) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ P, Projective P → Projective (F.obj P)) : Red b a (F.obj Z) ((F.mapHomologicalComplex _).obj K) := by
  let s (j P) : (F.mapHomologicalComplex _).obj (sing j P) ≅ sing j (F.obj P) := (singleMapHomologicalComplex F _ j).app P
  induction h with
  | base => exact .left (s a Z).hom inferInstance .base
  | left f hf _ ih => exact .left _ ((good_map F).quasiIso hf) ih
  | right f hf _ ih => exact .right _ ((good_map F).quasiIso hf) ih
  | step j P e f h1 h2 hP hN _ ih =>
    exact .step j _ ((F.mapHomologicalComplex _).mapIso e ≪≫ s j P) _ h1 h2 (hF P hP) ((good_map F).isCone hN) ih

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
