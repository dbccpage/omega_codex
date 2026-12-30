import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzZero
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzBoundary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowFaceData
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CommutingMaps
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.KatzOperator
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
open ArtinAllFields.Zeta (zetaOne)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}

section
variable {K L B B' : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing B] [Algebra ℤ_[p] B] [Algebra W B] [CommRing B'] [Algebra ℤ_[p] B'] [Algebra W B']
  {X : Side p K} {V : Set (Pl K)} {δ : Fin 1 → (Af K)ˣ →* Bˣ} {ψ : (Af K)ˣ →* Bˣ}

theorem cls_mul {T} {la : (Af K)ˣ → B} (h : IsClassFn V ψ) (le : V ⊆ T) (cl : IsClassFn T la) : IsClassFn T fun x => la x * ψ x :=
  Pat.cls_comp₂ cl (Pat.RankOne₂.cls_mono h le) fun a b => a * b.val

theorem IsGlob.hasMass_hecke (g : IsGlob p V (δ 0) ψ) (κ : X.KroneckerData B) {v} (hv : v ∉ V) (k) :
    HasMass V (δ 0) ψ (Pat.isDG_ordinaryChains X V δ ∅) ((Oper.hecke X V v k).on (X.principalSeriesAt B V δ) ∅) (if k = 0 then 1 else if k = 1 then -ψ (unif v) else 0) := by
  have sc {M : Type} [AddCommGroup M] [Module B M] [Ch.DifferentialGrading M] (h : Ch.IsDifferentialGraded B M) {f : Module.End B M} {c : B} (hom : Ch.IsHom 0 f) (e : ∀ z, f z = c • z) (y) :
      (h.toHom h f).f 0 y = c • y := h.val_injective ((h.val_toHom h hom y).trans ((e _).trans (map_smul ..).symm))
  have eq {Ψ} (e : Ψ = X.one V (δ 0)) (ne : k ≠ 1) (z) : Cx.hecke v k Ψ z = (if k = 0 then 1 else 0 : B) • z := by
    subst e; rw [Zeta.RankOneChains.hecke_eq X g.ok hv, if_neg ne]; split_ifs <;> simp
  obtain ⟨m, a, b, -, t, -⟩ := Pat.RankOne₂.exists_mass X κ g.ok g.cls g.eq (Pat.RankOne₂.ord_one X V δ ∅) (Pat.isDG_ordinaryChains X V δ ∅) rfl
  have su : X.IsSupp V ∅ := fun _ h => h.elim
  rw [StageRingComparison.hecke_on δ g.ok.lev su hv]
  refine ⟨m, a, b, t, ?_⟩
  obtain rfl | ne := eq_or_ne k 1; · exact t v hv
  rw [if_neg ne]
  exact fun y => (congrArg m (sc (Pat.isDG_ordinaryChains X V δ ∅) ((X.isMap_hecke g.ok.lev hv su k).isHom X.valid_sys X.valid_sys) (eq (Pat.RankOne₂.ord_one X V δ ∅) ne) y)).trans (m.map_smul _ _)

theorem hasBdAt {n' : ℕ} [NeZero n] [NeZero n'] {T : Oper (n + n') B X V} {b len T₁ T₂} (h : T.HasBd b ∅ ∅ len T₁ T₂) {δ : Fin (n + n') → (Af K)ˣ →* Bˣ} (ch : IsChar p V δ) {δ₁ δ₂}
    (e₁ : δ₁ = δ ∘ Fin.castAdd n') (e₂ : δ₂ = δ ∘ Fin.natAdd n) : T.HasBdAt b δ δ₁ δ₂ len T₁ T₂ := by
  subst e₁ e₂
  have bij := Face.bijOn_twSub (X := X) (n' := n') (π₀ := X.principalSeriesAt B V (δ ∘ Fin.castAdd n')) ch.lev ch.nil
  simp only [Face.twSub_flagged_eq_flagged_eps_pow] at bij
  have := h B B B B (.id B) _ _ _ _ _ _ _ (Face.isStep_flagged_pair (X := X) (W := B) ch) (Face.isProd_left _ ⟨ch.lev, ch.nil, fun _ => ch.smooth _⟩) rfl bij
    (by simp [HasCen]) (by simp [HasCen])
  simp only [PatchedKunneth.Row.push_self] at this
  exact this

theorem exists_zetaKernel_eq_of_isNilpotent (κ : X.KroneckerData W) (nil : IsNilpotent (p : B)) : ∃ k : X.KroneckerData B, Zeta.kernel k 1 1 = StageRingComparison.ker 1 B κ :=
  (Zeta.exists_kernel_eq_map κ (⟨algebraMap W B, EndMap.map_padic nil _⟩ : W →ₐ[ℤ_[p]] B)).imp fun _ e => funext₂ (e 1 1)

theorem zetaOne_same {κ : X.KroneckerData W} {X' : Side p L} {κ' f g V'} (s : StageRingComparison.SameKroneckerClass κ X' κ' f g) (e : g '' V = V') (lev : IsLev p V) (nil : IsNilpotent (p : B')) (φ : B' →ₐ[W] B)
    {k : X.KroneckerData B} {k' : X'.KroneckerData B'} (a : Zeta.kernel k 1 1 = StageRingComparison.ker 1 B κ) (b : Zeta.kernel k' 1 1 = StageRingComparison.ker 1 B' κ') {la : (Af L)ˣ → B'} (cl : IsClassFn V' la) :
    zetaOne k V (fun x => φ (la (f x))) = φ (zetaOne k' V' la) := by
  cases s
  obtain rfl : V = V' := by simpa using e
  exact Zeta.zetaOne_map k' lev nil (⟨φ.toRingHom, EndMap.map_padic (by simpa using nil.map φ) _⟩ : B' →ₐ[ℤ_[p]] B) (fun s U => by rw [a, b]; exact (φ.commutes _).symm) cl

variable (n) in
theorem stage_katz (κ : X.KroneckerData W) (b) (lev : IsLev p V) : ∃ w : Wˣ, ∀ (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra W B], IsNilpotent (p : B) → ∀ la : (Af K)ˣ → B, IsClassFn V la →
    ∃ (len : ℕ) (T : ℕ → Oper (n + 1) B X V) (l : ℕ → (Af K)ˣ → B), (∀ a, IsClassFn V (l a)) ∧
      (∀ 𝒵₁ 𝒵₂, (Oper.zeta X V V (StageRingComparison.ker (n + 1 + 1) B κ) la).HasBd b 𝒵₁ 𝒵₂ len T fun a => Oper.zeta X V V (StageRingComparison.ker 1 B κ) (l a)) ∧ ∀ Z : ((Af K)ˣ → B) → B, Pat.ClsLin V Z →
      Oper.zeta X V V (StageRingComparison.ker (n + 1) B κ) (fun x => algebraMap W B w * Z fun h => la (x * h)) = ∑ a ∈ Finset.range len, Z (l a) • T a := by
  obtain ⟨w, u, H⟩ := hasBd_katz (n + 1) 1 κ
  refine ⟨u b • w, fun B _ _ _ nil la cl => ?_⟩
  obtain ⟨len, l₁, l₂, c, e⟩ : ∃ (len : ℕ) (l₁ l₂ : ℕ → (Af K)ˣ → B), (∀ a, IsClassFn V (l₁ a) ∧ IsClassFn V (l₂ a)) ∧ ∀ x y, la (x * y) = ∑ a ∈ Finset.range len, l₁ a x * l₂ a y := by
    obtain ⟨ι, _, e, g, c, h⟩ := Zeta.FrameConstruction.cls_decomp X lev.finite cl
    obtain ⟨len, ⟨q⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨len, fun a => if h : a < len then e (q.symm ⟨a, h⟩) else la, fun a => if h : a < len then fun y => la (g (q.symm ⟨a, h⟩) * y) else la, fun a => ?_, fun x y => ?_⟩
    · dsimp only; split_ifs; exacts [⟨c _, Zeta.FrameConstruction.cls_shift cl _⟩, ⟨cl, cl⟩]
    · rw [h, ← q.symm.sum_comp]; simp only [Finset.sum_range, Fin.is_lt, dif_pos]
  refine ⟨len, _, l₂, fun a => (c a).2, H b B nil V V lev le_rfl len la l₁ l₂ cl c e, fun Z lin => ?_⟩
  have z {la} (h : IsClassFn V la) : X.IsStdZ V (StageRingComparison.ker (n + 1) B κ) la := Side.isStdZ lev nil (StageRingComparison.isKernel κ nil) h
  have sum (r : ℕ → B) (k) : IsClassFn V (∑ a ∈ Finset.range k, r a • l₁ a) ∧
      Oper.zeta X V V (StageRingComparison.ker (n + 1) B κ) (∑ a ∈ Finset.range k, r a • l₁ a) = ∑ a ∈ Finset.range k, r a • Oper.zeta X V V (StageRingComparison.ker (n + 1) B κ) (l₁ a) := by
    induction k with
    | zero => exact ⟨Pat.cls_const 0, by simpa using Oper.zeta_linear (z (la := 0) (Pat.cls_const 0)) (z (la := 0) (Pat.cls_const 0)) le_rfl 1⟩
    | succ k h => rw [Finset.sum_range_succ_comm, Finset.sum_range_succ_comm, Oper.zeta_linear (z (c k).1) (z h.1) le_rfl, h.2]; exact ⟨Pat.cls_comp₂ (c k).1 h.1 (r k * · + ·), rfl⟩
  simp only [smul_smul, ← (sum _ _).2]
  refine congrArg _ (funext fun x => ?_)
  rw [lin.sum (fun a : Fin len => l₁ a x) (fun a => (c a).2) (Pat.cls_const 0) (funext fun y => by simp [e, Finset.sum_range]), lin.zero, add_zero, Finset.mul_sum, Finset.sum_apply,
    Finset.sum_range]
  exact Finset.sum_congr rfl fun a _ => (mul_assoc ..).symm.trans (mul_rotate ..).symm
end

theorem form_congr (l : Pat.IsLim StageUltrafilter₃ x) {K : Type} [Field K] [NumberField K] {T : StageIndex₂ → Set (Pl K)} {Z : ∀ i : StageIndex₂, ((Af K)ˣ → R i.1) → R i.1} (lin : ∀ i, Pat.ClsLin (T i) (Z i))
    {la la' : ∀ i : StageIndex₂, (Af K)ˣ → R i.1} (cl : ∀ᶠ i in StageUltrafilter₃, IsClassFn (T i) (la i) ∧ IsClassFn (T i) (la' i))
    (e : ∀ a : StageIndex₂ → (Af K)ˣ, x (fun i => la i (a i)) = x fun i => la' i (a i)) : x (fun i => Z i (la i)) = x fun i => Z i (la' i) := by
  obtain ⟨r, g, z, m⟩ := l.exists_gen (𝔟 := ⊥) (f := fun i a => la i a - la' i a) fun a => by
    have := sub_eq_zero.2 (e a)
    rwa [← x.map_sub] at this
  let c (i : StageIndex₂) := Function.invFun fun c : Fin r → R i.1 => ∑ t, c t * g t i
  rw [l.congr (b := ∑ t, g t * (fun i => Z i fun a => c i (la i a - la' i a) t) + fun i => Z i (la' i)) (cl.mono fun i h => ?_)]
  · simp [Ideal.mem_bot.1 (z _)]
  rw [Pi.add_apply, Finset.sum_apply]
  refine (lin i).sum (g · i) (fun t => Pat.cls_comp₂ h.1 h.2 fun a b => c i (a - b) t) h.2 (funext fun a => eq_add_of_sub_eq ?_)
  rw [Finset.sum_apply]
  exact (Function.invFun_eq (Ideal.mem_span_range_iff_exists_fun.1 (m i a))).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)

theorem ae {P : ℕ → Prop} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := Pat.StageUltrafilter₃.of_forall fun _ => h

variable {D} {ψ : ∀ i : StageIndex₂, (Af D.K)ˣ →* (R i.1)ˣ} {κ : D.KroneckerClassFamily₂ W} {k : ∀ i : StageIndex₂, D.X.KroneckerData (R i.1)}

theorem IsSec.eq_chr {N j} {χ : S.H →* (StageRingProduct R)ˣ} (h : IsSec D χ ψ) {φ : ∀ i : StageIndex₂, Pat.StageRing W (S.Tor N) i.1 →ₐ[W] R i.1}
    (eφ : ∀ (i : StageIndex₂) (a : S.H), φ i (Pat.StageRing.of W (QuotientGroup.mk (S.emb j a))).val = (χ a).val i) (b : StageIndex₂ → (Af D.K)ˣ) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (ψ i (b i)).val = φ i (Pat.chrCl W (S.glob j) i (FixedFieldPlaces.up F D.fld i.2 (b i))).val := by
  filter_upwards [h.lim b, Pat.toCl_eq S fun i => FixedFieldPlaces.up F D.fld i.2 (b i)] with i e t
  simp only [e, Pat.chrCl, MonoidHom.comp_apply, t, Sh.Num.limCl_eq, ← eφ]
  generalize S.recCl _ = c
  rfl

theorem zeta_up {N} (lim : Pat.IsLim StageUltrafilter₃ x) (φ : ∀ i : StageIndex₂, Pat.StageRing W (S.Tor N) i.1 →ₐ[W] R i.1) {κ₀} (kr : D.IsEventuallySameKroneckerClass κ₀ κ) (hk : ∀ i, Zeta.kernel (k i) 1 1 = StageRingComparison.ker 1 (R i.1) (κ i.2))
    {f : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1} {g : ∀ i : StageIndex₂, Pat.StageIdeles F i → Pat.StageRing W (S.Tor N) i.1} (cf : ∀ i : StageIndex₂, IsClassFn (D.lev S i.2) (f i)) (c : ∀ i : StageIndex₂, IsClassFn (S.st i.2) (g i))
    (e : ∀ b : StageIndex₂ → (Af D.K)ˣ, (x fun i => f i (b i)) = x fun i => φ i (g i (FixedFieldPlaces.up F D.fld i.2 (b i)))) :
    (x fun i => zetaOne (k i) (D.lev S i.2) (f i)) = x fun i => φ i (zetaOne (Pat.KroneckerClassFamily.kr F (S.Tor N) κ₀ i) (S.st i.2) (g i)) := by
  have nil (i : StageIndex₂) : IsNilpotent (p : R i.1) := by simpa using Pat.StageRing.nil.map (φ i)
  have lin (i : StageIndex₂) : Pat.ClsLin (D.lev S i.2) (zetaOne (k i) (D.lev S i.2)) := fun _ _ => Zeta.zetaOne_lin (k i) (D.isLev S i.2) (nil i)
  have up := StageRingComparison.cls_up D fun i => Pat.cls_comp (c i) (φ i)
  rw [form_congr lim (la' := fun i a => φ i (g i (FixedFieldPlaces.up F D.fld i.2 a))) lin (.and (.of_forall cf) up) e]
  refine lim.congr ((ae (kr.same.and (FixedFieldPlaces.placeToStage_lev D S))).mono fun i s => ?_)
  exact zetaOne_same s.1 s.2 (D.isLev S _) Pat.StageRing.nil (φ i) (hk i) (κ₀.zetaKernel_eq_ker i) (c i)

set_option maxHeartbeats 500000 in
theorem IsSec.approx_down {N j} {y : Datum N (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor N) A} (h : IsSec D (y.δ j) ψ) (lim : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) {κ₀} (kr : D.IsEventuallySameKroneckerClass κ₀ κ)
    (hk : ∀ i, Zeta.kernel (k i) 1 1 = StageRingComparison.ker 1 (R i.1) (κ i.2)) {l : S.LevelClassGroup → S.𝔸 (OO W) N} (hl : CyclicPatchedModules.IsLetter l) {la} (ap : D.Approx x (δ ∘ l) la) :
    D.Approx x (δ ∘ CyclicPatchedModules.conv (CyclicPatchedModules.shift (S.glob j) ((Pat.real κ₀).katz S)) l) fun i a => zetaOne (k i) (D.lev S i.2) fun h => la i (a * h) * ψ i h := by
  obtain ⟨φ, eφ, eδ⟩ := un
  obtain ⟨l₀, a₀⟩ : ∃ l₀, Pat.Approx l l₀ := ⟨_, Pat.approx_spec hl⟩
  refine ⟨fun i => Pat.cls_translates D.X (D.isLev S _) (ap.cls i) fun f => zetaOne (k i) (D.lev S i.2) fun h => f h * ψ i h, fun a => ?_⟩
  have d := congrArg δ ((a₀.down κ₀ hl le_rfl (S.glob j)).lim fun i => FixedFieldPlaces.up F D.fld i.2 (a i))
  rw [CyclicPatchedModules.PolarWords.comp_lower, eδ] at d
  simp only [Sh.Num.limCl_eq]
  refine .trans ?_ d
  have c (i : StageIndex₂) := cls_mul (Pat.isClassFn_chrCl W (S.glob j) i) le_rfl (Zeta.FrameConstruction.cls_shift (a₀.cls i) (FixedFieldPlaces.up F D.fld i.2 (a i)))
  have cf (i : StageIndex₂) := cls_mul (h.cls i) le_rfl (Zeta.FrameConstruction.cls_shift (ap.cls i) (a i))
  have key := zeta_up lim φ kr hk cf c
  unfold Pat.down
  refine key fun b => ?_
  have m (u v : StageRingProduct R) : (x fun i => u i * v i) = x u * x v := x.map_mul u v
  simp only [map_mul (φ _), ← (FixedFieldPlaces.up F D.fld _).map_mul]
  rw [m, m, lim.congr (h.eq_chr (fun i => eφ i j) b), ← eδ fun i => l₀ i (FixedFieldPlaces.up F D.fld i.2 (a i * b i)), a₀.lim, ap.lim_up, Function.comp_apply]

theorem IsSec.frob {N j} {y : Datum N (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor N) A} (h : IsSec D (y.δ j) ψ) (lim : Pat.IsLim StageUltrafilter₃ x) (un : y.Under x δ) {v} (hv : v ∉ S.primes) :
    (x fun i => ψ i (unif (D.pl v i.2))) = δ.chr (S.glob j (S.toCl (Gal.frob v))) := by
  obtain ⟨φ, eφ, eδ⟩ := un
  have f := (D.isLimCl S).frob v.place (mt S.mem_primes.2 hv) _ (FixedFieldPlaces.isFrob_frob v)
  rw [F.prime_place] at f
  refine .trans ?_ (congrArg δ (Pat.lim_of (g := fun _ => S.emb j (S.sec (S.toCl (Gal.frob v)))) tendsto_const_nhds))
  simp only [eδ, eφ, ← f]
  exact lim.congr (h.lim _)

variable {y : Datum (n + 1 + 1) (StageRingProduct R) S} (h : IsSec D (y.δ (Fin.last _)) ψ) (ok : y.Ok) (full : S.Full) (b : Bool)
include h ok full

theorem IsSec.lowers (t : D.OperatorTensorSum (n + 1) 1 S R) (c : ℕ → StageRingProduct R) {T T'} (bd : ∀ 𝒵₁ 𝒵₂, t.IsBd b 𝒵₁ 𝒵₂ T)
    (cen : ∀ a i v k, (t.snd a i * Oper.hecke _ _ v k - Oper.hecke _ _ v k * t.snd a i).Null) (eq : ∀ i, T' i = t.comb c i)
    (mass : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ δ : Fin 1 → _, IsGlob p (D.lev S i.2) (δ 0) (ψ i) → ∀ a,
      HasMass (D.lev S i.2) (δ 0) (ψ i) (Pat.isDG_ordinaryChains D.X (D.lev S i.2) δ ∅) ((t.snd a i).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) δ) ∅) (c a i)) : Lowers D b y T T' :=
  ⟨t, c, Filter.Eventually.mono (bd (fun _ => ∅) fun _ => ∅) fun i k => hasBdAt k (D.isChar ok i) rfl (funext (Fin.forall_fin_one.2 rfl)),
    fun s v k => .of_forall fun i => cen (s i) i v k, (mass.and (h.isGlob ok full)).mono fun i m =>
    ⟨eq i, fun a => (m.1 (D.stageCharacter₂ (sub y fun _ => Fin.last _) i) m.2 a).onZero m.2 fun v => cen a i v 1⟩⟩

theorem IsSec.lowers_hecke (κ : ∀ i : StageIndex₂, D.X.KroneckerData (R i.1)) {v} (hv : v ∉ S.primes) : Lowers D b y (D.hecke _ S R v 0) (D.hecke _ S R v 0) ∧
    ∀ k, Lowers D b y (D.hecke _ S R v (k + 1)) fun i => D.hecke _ S R v (k + 1) i - (ψ i (unif (D.pl v i.2))).val • D.hecke _ S R v k i := by
  have key (k T' eq) := h.lowers ok full b _ (fun a i => if k - a = 0 then 1 else if k - a = 1 then -ψ i (unif (D.pl v i.2)) else 0) (T' := T') (PatchedKunneth.Bd.isBd_hecke D hv k b)
    (fun a i w j => (congrArg Oper.Null (sub_eq_zero.2 (ExactFreeChains.hecke_comm (D.isLev S _) _ _ _ _))).mpr Oper.null_zero) eq
    ((ae (D.mem_lev S v)).mono fun i m δ g a => g.hasMass_hecke (κ i) (mt m.1 hv) _)
  refine ⟨key _ _ fun i => by simp [Sh.Num.OperatorTensorSum.comb], fun k => key _ _ fun i => ?_⟩
  simp only [Sh.Num.OperatorTensorSum.comb, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero fun a m => by rw [Finset.mem_range] at m; rw [if_neg (by omega), if_neg (by omega), zero_smul]]
  simp [neg_add_eq_sub]

theorem IsSec.lowers_katz (hk : ∀ i, Zeta.kernel (k i) 1 1 = StageRingComparison.ker 1 (R i.1) (κ i.2)) : ∃ w : ℕ → Wˣ, ∀ la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1, (∀ i : StageIndex₂, IsClassFn (D.lev S i.2) (la i)) →
    Lowers D b y (D.katz _ S κ S la) (D.katz _ S κ S fun i a => algebraMap W _ (w i.2) * zetaOne (k i) (D.lev S i.2) fun h => la i (a * h) * ψ i h) := by
  choose w H using fun m => stage_katz n (κ m) b (D.isLev S m)
  refine ⟨w, fun la cl => ?_⟩
  choose len T l c bd eq using fun i : StageIndex₂ => H i.2 (R i.1) (ok.ring _).nil (la i) (cl i)
  refine h.lowers ok full b ⟨len, fun a i => T i a, fun a => D.katz 1 S κ S (l · a)⟩ (fun a i => zetaOne (k i) (D.lev S i.2) fun h => l i a h * ψ i h)
    (fun _ _ => .of_forall fun i => bd i _ _) (fun a i v j => ?_) (fun i => eq i (fun f => zetaOne (k i) (D.lev S i.2) fun h => f h * ψ i h) fun f g cf cg r => ?_)
    (.of_forall fun i δ g a => g.hasMass_zeta (k i) (hk i) le_rfl (D.isLev S _) (c i a))
  · have := (Oper.hecke_zeta (Side.isStdZ (D.isLev S i.2) (ok.ring _).nil (StageRingComparison.isKernel (N := 1) (κ i.2) (ok.ring _).nil) (c i a)) v j).sandwich (-1) 1
    have e {Q : Type 1} [Ring Q] (a b : Q) : -1 * (a - b) * 1 = b - a := by simp
    exact (congrArg Oper.Null (e _ _)).mp this
  · exact .trans (congrArg _ (funext fun _ => by simp [add_mul, mul_assoc]))
      (Zeta.zetaOne_lin (k i) (D.isLev S _) (ok.ring _).nil (cls_mul (h.cls i) le_rfl cf) (cls_mul (h.cls i) le_rfl cg) r)

end ArtinAllFields.EF.MC.MainConjecturePropagation.KatzOperator
