import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionNullHomotopy.NullHomotopy
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionNullHomotopy.Cone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ConeNullhomotopicModP
open CategoryTheory ArtinAllFields.EF.Sh _root_.ArtinAllFields _root_.ArtinAllFields.Cx Function

theorem smul_id_pow {R : Type} [CommRing R] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] {V : 𝒞} (a : R) (m : ℕ) :
    HPow.hPow (α := End V) (a • 𝟙 V) m = a ^ m • 𝟙 V := by
  induction m with
  | zero => simp [CategoryTheory.End.one_def]
  | succ m ih => rw [pow_succ, ih]; change (a • 𝟙 V) ≫ (a ^ m • 𝟙 V) = _; rw [Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']

theorem isAt_compactInd {N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {T : Set (Pl K)} {J : Subgroup (GA K N)}
    (W : Rep.{0} R J) : IsAt T ((compactInductionFunctor R T J).obj W) := by
  have off (f : indSub {b : GA K N × J × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} W) (a) : f.1 (part T a) = f.1 a :=
    Par.apply_part (by simp [part_part, Lc.part_empty]) f.2 a
  exact ⟨isSmoothRep_ind _ _, fun g => LinearMap.ext fun f => Subtype.ext (funext fun a => show f.1 (_ * a) = f.1 (_ * a) by
    rw [← off, ← off f (g⁻¹ * a)]; simp [part_part])⟩

def reductionModScalar {R G : Type} [CommRing R] [Group G] (q : R) (W : Rep.{0} R G) : Rep.{0} R G :=
  .of (X := W ⧸ LinearMap.range (q • LinearMap.id : W →ₗ[R] W))
    { toFun := fun g => Submodule.mapQ _ _ (W.ρ g) fun _ ⟨y, hy⟩ => ⟨W.ρ g y, by simp [← hy]⟩
      map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
      map_mul' := fun g g' => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }

def toReductionModScalar {R G : Type} [CommRing R] [Group G] (q : R) (W : Rep.{0} R G) : W ⟶ reductionModScalar q W :=
  Rep.ofHom ⟨Submodule.mkQ _, fun _ => rfl⟩

def smulIdHom {R G : Type} [CommRing R] [Group G] (q : R) (W : Rep.{0} R G) : W ⟶ W := q • 𝟙 W

theorem toReductionModScalar_zero {R G : Type} [CommRing R] [Group G] (q : R) (W : Rep.{0} R G) (w : W) :
    (toReductionModScalar q W).hom w = 0 ↔ ∃ y, q • y = w := Submodule.Quotient.mk_eq_zero _

variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R]

theorem cind_exact_reductionModScalar {T : Set (Pl K)} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt T J) (q : R) (W : Rep.{0} R J) (sm : IsSmoothRep W) :
    Exact (q • 𝟙 ((compactInductionFunctor R T J).obj W) : _ ⟶ _).hom ((compactInductionFunctor R T J).map (toReductionModScalar q W)).hom ∧
      Surjective ((compactInductionFunctor R T J).map (toReductionModScalar q W)).hom := by
  have sm' : IsSmoothRep (reductionModScalar q W) := fun v => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    exact (sm w).mono fun g hg => congrArg (Submodule.mkQ _) hg
  obtain ⟨C, hC⟩ := h.exists_sum
  obtain ⟨e, he⟩ := hC R W sm
  obtain ⟨e', he'⟩ := hC R _ sm'
  refine ⟨fun f => ⟨fun hf => ?_, ?_⟩, fun f => ?_⟩
  · have : e f ∈ LinearMap.range (q • LinearMap.id : (C →₀ W) →ₗ[R] _) := by
      rw [← Finsupp.sum_single (e f)]
      refine Submodule.sum_mem _ fun c _ => ?_
      have z : (toReductionModScalar q W).hom (e f c) = 0 := by rw [he]; exact congr(($hf).1 c)
      obtain ⟨y, hy⟩ := (toReductionModScalar_zero q W _).1 z
      exact ⟨Finsupp.single c y, by simp [← hy]⟩
    obtain ⟨y, hy⟩ := this
    exact ⟨e.symm y, e.injective (by
      change e (q • e.symm y) = e f
      rw [map_smul, e.apply_symm_apply]; simpa using hy)⟩
  · rintro ⟨g, rfl⟩
    exact Subtype.ext (funext fun a => (toReductionModScalar_zero q W _).2 ⟨g.1 a, rfl⟩)
  · choose l hl using fun v : reductionModScalar q W => Submodule.mkQ_surjective _ v
    refine ⟨e.symm ((e' f).mapRange (fun v => if v = 0 then 0 else l v) (by simp)), e'.injective (Finsupp.ext fun c => ?_)⟩
    rw [he', he']
    change (toReductionModScalar q W).hom ((e.symm _).1 c) = _
    rw [← he, e.apply_symm_apply, Finsupp.mapRange_apply, he']
    split_ifs with z
    · rw [z]; exact map_zero _
    · exact hl _

section
variable [IsSt p R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K}
  (hc : IsChar p S δ) (le : B.V ⊆ S) {A A' : Set (Pos K)} (hA : X.IsSupp S A) (hA' : X.IsSupp S A') (inv : B.Inv X A)
  (inv' : B.Inv X A') (sub : A' ⊆ A) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (s : R)
  (key : ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
    ∀ z : (X.rel (coef S (cong p K N) (indSub (parRel X S δ B) ((compactInductionFunctor R B.V J).obj W))) A' A).Ch, Ch.DifferentialGrading.d z = 0 →
      ∃ z', Ch.DifferentialGrading.d z' = s • z)
include hc le hA hA' inv inv' sub hJ key


theorem kills_obj (W : Rep.{0} R J) (sm : IsSmoothRep W) (tr : ∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) :
    Kills (p : R) s (CochainComplex.mappingCone ((chainsRestrict X S (parRel X S δ B) sub).app ((compactInductionFunctor R B.V J).obj W))) := by
  have hΦ := isEx_par X hc le hA inv
  have hΦ' := isEx_par X hc le hA' inv'
  haveI := hΦ.linear
  haveI := hΦ'.linear
  let V := (compactInductionFunctor R B.V J).obj W
  let W' := reductionModScalar (p : R) W
  let V' := (compactInductionFunctor R B.V J).obj W'
  let q : V ⟶ V' := (compactInductionFunctor R B.V J).map (toReductionModScalar (p : R) W)
  obtain ⟨ex, su⟩ := cind_exact_reductionModScalar hJ (p : R) W sm
  have at₁ : IsAt B.V V := isAt_compactInd W
  have at₂ : IsAt B.V V' := isAt_compactInd W'
  have surj {F : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R} [F.Additive] (h : IsEx B.V F) (j : ℤ) : Surjective ((F.map q).f j).hom := by
    have := h.exact q (0 : V' ⟶ V') at₁ at₂ at₂ (fun x => ⟨fun _ => su x, fun _ => rfl⟩) j
    exact fun y => (this y).1 (by simp)
  have ker {F : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R} [F.Additive] [F.Linear R] (h : IsEx B.V F) (j : ℤ) (x) :
      (((F.map q).f j).hom x = 0 → ∃ y, x = (p : R) • y) ∧ ((F.map q).f j).hom ((p : R) • x) = 0 := by
    have := h.exact ((p : R) • 𝟙 V) q at₁ at₁ at₂ ex j
    refine ⟨fun hx => ((this x).1 hx).imp fun y hy => ?_, (this _).2 ⟨x, by simp⟩⟩
    simpa using hy.symm
  refine kills_cone _ ((chainsRestrict X S (parRel X S δ B) sub).app V') ((chains X S (parRel X S δ B) A).map q) ((chains X S (parRel X S δ B) A').map q) ((chainsRestrict X S (parRel X S δ B) sub).naturality q).symm (surj hΦ) (surj hΦ')
    (fun j x => (ker hΦ j x).1) (fun j x => (ker hΦ' j x).1) (fun j x => (ker hΦ j x).2) (fun j x => (ker hΦ' j x).2) ?_
  have p0 (w : W') : p • w = 0 := by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    have e0 : (toReductionModScalar (p : R) W).hom ((p : R) • w) = 0 := (toReductionModScalar_zero (p : R) W _).2 ⟨w, rfl⟩
    rw [map_smul, Nat.cast_smul_eq_nsmul] at e0
    exact e0
  have tr' (g : J) (hg : g.1 ∈ J₀) : W'.ρ g = 1 := Submodule.linearMap_qext _ (LinearMap.ext fun w => by
    obtain ⟨y, hy⟩ := tr g hg w
    refine (Submodule.Quotient.eq _).2 ⟨y, ?_⟩
    simp [hy, Nat.cast_smul_eq_nsmul])
  let h := (X.valid_sys (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V') (A := A)).isDifferentialGraded₂
  let h' := (X.valid_sys (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V') (A := A')).isDifferentialGraded₂
  obtain ⟨hi, hr, inj, exc, sur⟩ := X.exact_rel (S := S) (U := cong p K N) (π := indSub (parRel X S δ B) V') sub
  have res (j : ℤ) (z) : h'.val j ((((chainsRestrict X S (parRel X S δ B) sub).app V').f j).hom z) =
      ((X.sys (coef S (cong p K N) (indSub (parRel X S δ B) V')) A).map (X.sys (coef S (cong p K N) (indSub (parRel X S δ B) V')) A') id id) (h.val j z) :=
    h.val_toHom h' (isHom_sysOf X S (parRel X S δ B) (𝟙 V') sub) z
  refine fun i j k hij hjk z hz => cone_closed ((chainsRestrict X S (parRel X S δ B) sub).app V') (fun j y => ?_) (fun j k l hjk hkl z dz rz => ?_) hij hjk z hz
  · obtain ⟨x, hx⟩ := sur (h'.val j y)
    refine ⟨⟨_, h.part_mem (-j) x⟩, h'.val_injective ((res j _).trans ((hr.deg.map_part h h' _ x).trans ?_))⟩
    rw [hx, add_zero, h'.part_self (h'.val_mem y)]
  obtain ⟨z₀, hz₀⟩ := (exc (h.val k z)).1 ((res k z).symm.trans ((congrArg (h'.val k) rz).trans (map_zero _)))
  have dz₀ : Ch.DifferentialGrading.d z₀ = 0 := inj (by
    refine ((hi.comm z₀).symm.trans ?_).trans (map_zero _).symm
    rw [hz₀]
    exact (h.val_d hkl z).symm.trans ((congrArg (h.val l) dz).trans (map_zero _)))
  obtain ⟨z', hz'⟩ := key W' p0 tr' z₀ dz₀
  refine ⟨⟨_, h.part_mem (-j) ((X.rel _ A' A).map (X.sys _ A) id id z')⟩, h'.val_injective ?_, h.val_injective ?_⟩
  · refine (res j _).trans (.trans ?_ (map_zero (h'.val j)).symm)
    refine (hr.deg.map_part h h' _ _).trans ?_
    rw [(exc _).2 ⟨z', rfl⟩, map_zero]
  · refine (h.val_d hjk _).trans ?_
    change Ch.DifferentialGrading.d (h.part (-j) _) = _
    rw [h.d_part, hi.comm, hz', map_smul, hz₀, map_smul, show -j - 1 = -k by omega, h.part_self (h.val_mem z)]
    exact (map_smul (h.val k) s z).symm

theorem rankAt_stage (Vp : RepCochainComplex R (GA K M)) (b : ℕ) (wi : Within b Vp)
    (ind : ∀ k, ∃ W : Rep.{0} R J, IsSmoothRep W ∧ Module.Free R W ∧ (∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) ∧
      Nonempty (Vp.X k ≅ (compactInductionFunctor R B.V J).obj W)) (n : ℤ) :
    ∃ a c g, s ^ (((1 : ℤ) - (n - b)).toNat * (2 * b + 1)) • 𝟙 (((tot (cn (chainsRestrict X S (parRel X S δ B) sub))).obj Vp).X n) =
      a ≫ ((tot (cn (chainsRestrict X S (parRel X S δ B) sub))).obj Vp).d (n - 1) n + ((tot (cn (chainsRestrict X S (parRel X S δ B) sub))).obj Vp).d n (n + 1) ≫ c + (p : R) • g := by
  have hΦ := isEx_par X hc le hA inv
  have hΦ' := isEx_par X hc le hA' inv'
  haveI := hΦ.linear
  haveI := hΦ'.linear
  refine exists_of_rankAt (IsSt.nil (p := p)) ?_
  have := rankAt_tot (Φ := cn (chainsRestrict X S (parRel X S δ B) sub)) (x := Ideal.Quotient.mk (Ideal.span {(p : R)})) (n := n) (r := 0) wi
    ((s ^ ((1 : ℤ) - (n - b)).toNat) • 𝟙 Vp) fun a ha => by
      obtain ⟨W, sm, fr, tr, ⟨e⟩⟩ := ind a
      have kl := kills_obj X hc le hA hA' inv inv' sub hJ s key W sm tr
      have md : IsMod B.V ((compactInductionFunctor R B.V J).obj W) := hJ.isMod sm
      have rk := rankAt_of_kills (fun i => free_cone _ (hΦ.free _ md (i + 1)) (hΦ'.free _ md i) rfl)
        (fun i hi => subsingleton_cone _ (hΦ.nonpos _ (i + 1) (by omega)) (hΦ'.nonpos _ i hi) rfl) kl (n := ((1 : ℤ) - (n - b)).toNat) (j := n - a) (by omega)
      have k := (rk.precomp ((cn (chainsRestrict X S (parRel X S δ B) sub)).map e.hom)).postcomp ((cn (chainsRestrict X S (parRel X S δ B) sub)).map e.inv)
      have e0 : ((cn (chainsRestrict X S (parRel X S δ B) sub)).map e.hom ≫ (s ^ ((1 : ℤ) - (n - b)).toNat • 𝟙 ((cn (chainsRestrict X S (parRel X S δ B) sub)).obj _))) ≫ (cn (chainsRestrict X S (parRel X S δ B) sub)).map e.inv =
          (cn (chainsRestrict X S (parRel X S δ B) sub)).map ((s ^ ((1 : ℤ) - (n - b)).toNat • 𝟙 Vp : Vp ⟶ Vp).f a) := by
        simp [← Functor.map_comp]
      rw [← e0]
      exact k
  simpa [smul_id_pow, ← pow_mul] using this

end
end ArtinAllFieldsProofs.ConeNullhomotopicModP
