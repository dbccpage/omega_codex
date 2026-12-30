import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.LeadingTerms
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Roots
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing ArtinSoluble.CA RankInduction₂ RankInduction₂.Fr LValueAlgebra
open Pat (OO StageIndex₂ ultraLimitHom)
open Sh (fixedPrimes)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W R L : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [CommRing R] [IsCNL R] [IsDomain R] [Algebra ℤ_[p] R] [FFinite p R] [Field L] {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Sh.Num F} {P : Gal.GPt F n R} {𝔰 : Ideal R}

open HomologicalComplex in
theorem actsBy_generalizedEigenspace_of_intertwines {Y Z : ArtinAllFields.OperatorCalculus.Cx L} {ι : Type} {c : Y ⟶ Z} (he : Sh.IsHomotopyEquivalence c) {a : ι → (Y ⟶ Y)} {b : ι → (Z ⟶ Z)} (car : ∀ i, a i ≫ c = c ≫ b i) (t k) :
    Module.finrank L (Sh.genEig Z b t k) = Module.finrank L (Sh.genEig Y a t k) ∧ ∀ T U θ, T ≫ c = c ≫ U → Sh.ActsBy (Sh.genEig Y a t k) T θ → Sh.ActsBy (Sh.genEig Z b t k) U θ := by
  obtain ⟨e, h⟩ : ∃ e : Y.homology k ≃ₗ[L] Z.homology k, ∀ T U, T ≫ c = c ≫ U → ∀ v, (homologyMap U k).hom (e v) = e ((homologyMap T k).hom v) := by
    obtain ⟨e, rfl⟩ := he
    refine ⟨(e.toHomologyIso k).toLinearEquiv, fun T U h v => ?_⟩
    have := congrArg (fun f : Y ⟶ Z => (homologyMap f k).hom v) h
    simp only [homologyMap_comp] at this
    exact this.symm
  have pw (i) (m : ℕ) (v) : (((homologyMap (b i) k).hom - t i • 1) ^ m) (e v) = e ((((homologyMap (a i) k).hom - t i • 1) ^ m) v) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [pow_succ', Module.End.mul_apply, ih]; simp [h _ _ (car i)]
  have : Sh.genEig Z b t k = (Sh.genEig Y a t k).map e.toLinearMap := Submodule.ext (e.surjective.forall.2 fun v => by
    simp only [Submodule.mem_map_equiv, e.symm_apply_apply, Sh.genEig, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, pw, e.map_eq_zero_iff])
  rw [this]
  exact ⟨e.finrank_map_eq _, fun T U θ c s => Set.forall_mem_image.2 fun v m => (h T U c v).trans (by rw [s v m, e.map_smul]; rfl)⟩

set_option maxHeartbeats 800000

theorem line_of_tight {g : 𝕋 (OO W) F n →+* L} (t : Tight 𝔣 𝔫 g) (ν : Purity₃.NumberedSplittingAlgebra 𝔣) {f : OO ν.Λ →+* L} (ov : f.comp ν.oo = g.comp 𝔣.ι) {H : F.Prime → Polynomial L}
    (e : ∀ a : (fixedPrimes F \ S.primes : Set _) × ℕ, (H a.1).coeff a.2 = g (tv a)) :
    letI V := 𝔫.heckePart (fixedPrimes F) (𝔫.sop ⊥ (f.comp (Sh.lim _)) ν.y.st) H (Sh.top (n + 1) 𝔫.K)
    Module.finrank L V = 1 ∧ ∀ T θ, ActsByScalar₂ 𝔣 𝔫 g T θ → Sh.ActsBy V (𝔫.sop ⊥ _ ν.y.st (ν.push 𝔫 T)) θ := by
  obtain ⟨c, he, car⟩ := ν.exists_homotopyEquivalence_ord_scx t.1 𝔫 ov
  have ph {v} (h : v ∉ S.primes) (k) : 𝔫.op (f.comp (Sh.lim _)) ⊥ (ν.push 𝔫 (𝔫.hecke _ S _ v k)) = 𝔫.op _ ⊥ (𝔫.hecke _ S _ v k) := by
    apply Sh.patchOp_congr; · exact ν.ae f
    exact (show ∀ᶠ i : StageIndex₂ in Sh.StageUltrafilter₃, 𝔫.pl v i.2 ∉ 𝔫.lev S i.2 from Filter.eventually_curry_iff.2 (.of_forall fun _ => (𝔫.mem_lev S v).mono fun m e => mt e.1 h)).mono fun i m =>
      Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev S _) (𝔫.isLev S _) _ m k
  obtain ⟨r, s⟩ := actsBy_generalizedEigenspace_of_intertwines he (a := fun a => 𝔣.op _ g (hk (V := fixedPrimes F) 𝔣 𝔫 a)) (b := fun a => 𝔫.sop ⊥ _ _ (𝔫.hecke _ S _ a.1 a.2))
    (fun a => (car _).trans (congrArg (c ≫ ·) (NatTrans.congr_app (ph a.1.2.2 a.2) _))) (fun a => (H a.1).coeff a.2) (Sh.top (n + 1) 𝔫.K)
  refine ⟨r.trans ?_, fun T θ sc => s _ _ θ (car T) ?_⟩ <;> rw [funext e]
  exacts [(t.2 _ le_rfl _).trans (by simp), fun v m => sc _ v ((t.eq le_rfl _).le m)]

variable [Algebra (OO W) R] {θ : 𝔣.Ops 𝔫 → R}

variable (P θ) in
def IsEis (𝔯 : Ideal R) (Λ : Type) [CommRing Λ] [IsCNL Λ] [Algebra W Λ] [Algebra ℤ_[p] Λ] : Prop :=
  ∃ (e : List Bool) (y : Sh.Datum (n + 1) Λ S) (φ : ∀ j, Sh.TruncatedStageRing 𝔣.Λ j →ₐ[W] Sh.TruncatedStageRing Λ j) (g : OO Λ →+* R ⧸ 𝔯), y.Small ∧ IsLocalHom g ∧
    (∀ c : StageIndex₂ → W, g (ultraLimitHom _ (algebraMap W Λ ∘ c)) = algebraMap _ _ (ultraLimitHom W c)) ∧
    (∀ i, ∀ w ∈ S, ∀ γ : F.G, ↑γ ∈ w.D → g (ultraLimitHom _ fun _ => (y.δ i (S.loc w γ)).1) = Ideal.Quotient.mk 𝔯 (P.χ i γ)) ∧
    ∀ T s, Central 𝔫 T → HasValue 𝔫 s n e y.st (𝔫.push S (R' := Sh.TruncatedStageRing Λ) (fun i => (φ i.1).toRingHom) T) → Ideal.Quotient.mk 𝔯 (θ T) = g (Sh.lim _ s)

theorem isEis [OverWitt p W] (h : OnSheet S P 𝔰) (inp : Inputs) (a : Simple 𝔣 𝔫 (RingHom.ker ((pointData P).hom (OO W)).toRingHom))
    (v : IsVal 𝔣 𝔫 ((pointData P).hom (OO W)).toRingHom ⊥ (.id R) θ) {𝔯 : Ideal R} [𝔯.IsPrime] (l : 𝔯 ≤ 𝔰) (t : ∀ j, P.t j ∈ 𝔯)
    (chain : ∃ 𝔮 : ℕ → Ideal R, Antitone 𝔮 ∧ 𝔮 0 ≤ 𝔯 ∧ (p : R) ∉ 𝔮 0 ∧ ∀ j, (𝔮 j).IsPrime ∧ ∀ i, P.t i ∈ 𝔮 j ↔ j ≤ i.1) : IsEis P θ 𝔯 𝔣.Λ := by
  refine NumberedRoots.of_selfNumbering 𝔣 h.deep (fun Λ _ _ _ _ => IsEis P θ 𝔯 Λ) fun ν => ?_
  obtain ⟨O, _, _, _, _, _, ⟨𝒪⟩⟩ := inp.exists_th F W
  obtain ⟨lo, -, of⟩ := pointData_spec 𝔣 h.isRep h.η_zero
  have com (c) : ((pointData P).hom (OO W)).toRingHom (algebraMap (OO W) _ c) = algebraMap _ R c := AlgHom.commutes _ c
  generalize ((pointData P).hom (OO W)).toRingHom = g at a v lo of com
  obtain ⟨_, _⟩ : ∃ _ : Algebra O ν.Λ, IsScalarTower O W ν.Λ := letI := ((algebraMap W ν.Λ).comp (algebraMap O W)).toAlgebra; ⟨this, .of_algebraMap_eq' rfl⟩
  obtain ⟨C, _, _, _, δ, f, s⟩ := exists_stand O ν h.f1 h.deep h.large h.isRep h.seed of
  obtain ⟨J, -, _, rfl⟩ := Sh.ChartCharacters.below s.flat (maximalIdeal C) 𝔯 (s.centre ▸ l)
  obtain ⟨Q, _, e, ld⟩ := s.isAt.elim fun Z ⟨_, _, _, w⟩ => LeadingTerms₂.exists_leads w s.flat J chain
  obtain ⟨L, _, u, rfl⟩ := Sh.ChartCharacters.exists_field Q
  replace e : RingHom.ker (u.comp f) = ⊥ := e
  have k : RingHom.ker ((u.comp f).comp g) = RingHom.ker g := congrArg (Ideal.comap g) e
  have : CharZero L := (RingHom.charZero_iff (ϕ := (u.comp f).comp (algebraMap ℤ_[p] R)) ((injective_iff_map_eq_zero _).2 fun a z => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at z
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ fun z => h.char (e.le (by rwa [RingHom.mem_ker, map_natCast]))) z)).1 inferInstance
  obtain ⟨_, _⟩ := ν.regular
  obtain ⟨on, ma⟩ := s.on 𝒪 h.f1
  obtain ⟨one, acts⟩ := line_of_tight (a.tight k) ν (f := u.comp (algebraMap _ C)) (by simp only [RingHom.comp_assoc, s.ov])
    (H := fun v => (𝒪.Th.hecke (δ.map (algebraMap _ C)) v).map u) fun a => by
      rw [Polynomial.coeff_map, ma _ a.1.2.2, ← of.hecke _ a.1.2.2, Sh.SolutionCorrespondence.eig_coeff 𝔣 g ⟨a.1, tame a.1.2.2⟩]; rfl
  obtain ⟨fs, val⟩ := s.atSeed.value (D := 𝔫) (𝒪 := 𝒪) (g := u) (on.eq_bot.le.trans bot_le) one ld
  obtain ⟨z, lz, eq⟩ := s.exists_point h.isRep J t
  refine ⟨fs, ν.y, fun j => ⟨(ν.st j).toRingHom, fun w => ((ν.st j).commutes (algebraMap W _ w)).trans (congrArg (algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ j)) (IsScalarTower.algebraMap_apply W 𝔣.Λ ν.Λ w).symm)⟩,
    z, ν.small, lz, fun c => (eq _ (algebraMap _ R (ultraLimitHom W c))).2 (congrArg _ ?_), fun i w m γ d => (eq _ _).2 (s.diag h.isRep J t i m γ d),
    fun T x c hv => ((eq _ _).2 (Ideal.Quotient.eq.2 (val (ν.push 𝔫 T) (f (θ T)) x (acts T _ ?_) hv)).symm).symm⟩
  · rw [← com, ← 𝔣.scalar]
    refine .trans (congrArg _ ?_) (RingHom.congr_fun s.ov _)
    rw [ν.oo_limO_eq_limO_algebraMap, IsScalarTower.algebraMap_eq W 𝔣.Λ ν.Λ]; rfl
  obtain ⟨-, K, _, j, w, kj, has, fr⟩ := v
  obtain ⟨_, w', ⟨ei, vec, -, ev⟩, -⟩ := a.on k
  obtain ⟨_, y, ne, i, (rfl : y * θ T = _)⟩ : ∃ b y : R, y ≠ 0 ∧ j y * w T = j b ∧ y * θ T = b := fr T c
  have := Simple.carry (h := g) (g := j) (g' := u.comp f) (by rwa [kj]) (a.tight k) (kj.le.trans bot_le) has ⟨ei, vec, ev⟩ c i
  rw [map_mul, mul_right_inj' fun z => ne (e.le z)] at this
  exact (show w' T = u (f (θ T)) from this) ▸ a.sc k ⟨ei, vec, ev⟩ c

end ArtinAllFields.EF.MC.MainConjecturePropagation
