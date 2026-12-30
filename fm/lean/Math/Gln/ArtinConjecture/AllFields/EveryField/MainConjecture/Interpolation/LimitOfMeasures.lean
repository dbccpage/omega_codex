import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Unit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit.Places
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberSystems
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Point
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open scoped RankInduction₂.Fr
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R O O' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing R] [IsCNL R] [CommRing O] [IsCNL O] [CommRing O'] [IsCNL O'] {S T : F.Lev} {Q : ℕ → F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
  {𝔷 : OperatorMeasure 𝔫}
open CoreGluing.MemberSystems

theorem isSeq (st : Stages S Q) {c : ℕ → ThetaCoefficientIndex F} (h : ∀ᶠ m in NatHyperfilter, MC.Mod (𝔷.X ⊔ Q m) (c m).S) : 𝔷.IsSeq S c :=
  (h.and (Th.lev_stages 𝔫 st)).mono fun _ ⟨h, e⟩ => ⟨⟨le_sup_left.trans h.1, h.2⟩, e ▸ 𝔫.lev_mono _ (le_sup_right.trans h.1) 0⟩

theorem coeff_measureRingMap_apply (f : R →+* O) [IsLocalHom f] (a : 𝔸 R T.LevelClassGroup) (U g k) : co (measureRingMap f a) U g k = f (co a U g k) := by
  rw [co, measureRingMap, Iwasawa.coeff_proj_mapCoeff, 𝕆.coeff_map, co]

theorem amap_eq_amap_of_co_eq {f : R →+* O'} [IsLocalHom f] {f' : O →+* O'} [IsLocalHom f'] {a : 𝔸 R T.LevelClassGroup} {b} (h : ∀ U g k, f (co a U g k) = f' (co b U g k)) :
    measureRingMap f a = measureRingMap f' b := Iwasawa.ext fun U => by
  ext q k
  induction q using QuotientGroup.induction_on with | _ g
  exact (coeff_measureRingMap_apply f a U g k).trans ((h ..).trans (coeff_measureRingMap_apply ..).symm)

section
open DeterminantLimit
variable (hK : IsFixedField F.G) (st : Stages T Q) {a' : ∀ m, 𝔸 O (Q m).LevelClassGroup}
include hK st

theorem exists_isLim (h : ∀ e : ℕ, ∃ N : ℤ, ∀ U : ∀ m, OpenSubgroup (Q m).LevelClassGroup, (∀ m (g : (Q m).LevelClassGroup), g ^ p ^ e ∈ U m) →
    ∀ᶠ m in NatHyperfilter, ∀ g, ∀ k < N, co (a' m) (U m) g k ∈ maximalIdeal O ^ e) : ∃ a : 𝔸 _ T.LevelClassGroup, IsLim a' a := by
  have po (U q) : Poles fun m => cf ((test hK st U).f m) (a' m) q := fun e => by
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem U
    replace hn (q : (test hK st U).Q) : q ^ p ^ n = 1 := QuotientGroup.induction_on q fun x => (QuotientGroup.eq_one_iff _).2 (hn x)
    obtain ⟨N, h⟩ := h (n + e)
    refine ⟨N, (h (fun m => openKernel ((test hK st U).f m)) fun m g => by rw [mem_openKernel, map_pow, pow_add, pow_mul, hn, one_pow]).mono fun m h k l => ?_⟩
    by_cases! z : ∀ x, (test hK st U).f m x ≠ q
    · simp [fibreMeasure_eq_zero _ _ z, (𝕆.isLinear_coeff k).map_zero]
    obtain ⟨x, rfl⟩ := z
    simp only [fibreMeasure_eq_coeff_proj _ _ (mem_openKernel _)]
    exact Ideal.pow_le_pow_right le_add_self (h x k l)
  choose y hy using fun U q => (po U q).exists
  refine ⟨Iwasawa.mk (fun U => .ofCoeff (Finsupp.equivFunOnFinite.symm (y U))) fun U V l => ?_, isLim_of hK st fun U q => by rw [cf_test_eq_coeff_proj]; exact hy U q⟩
  have k (σ τ : DeterminantLimit.Test T Q) (ψ : σ.Q →* τ.Q) (e : ∀ᶠ m in NatHyperfilter, ∀ x, ψ (σ.f m x) = τ.f m x) (y : σ.Q → _) (z q)
      (hy : ∀ q, IsLaurentUltralimit (fun m => cf (σ.f m) (a' m) q) (y q)) (hz : IsLaurentUltralimit (fun m => cf (τ.f m) (a' m) q) z) :
      Finsupp.mapDomain ψ (Finsupp.equivFunOnFinite.symm y) q = z := by
    rw [(hz.congr (e.mono fun m e => fibreMeasure_comp_eq_sum (σ.f m) _ _ ψ e q)).unique (.sum _ hy)]
    simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter]
  ext q : 2
  exact k (test hK st U) (test hK st V) (QuotientGroup.map U.toSubgroup V.toSubgroup (.id _) l)
    ((((fseq hK st).quo_spec U).comp (QuotientGroup.map U.toSubgroup V.toSubgroup (.id _) l)).unique ((fseq hK st).quo_spec V)) _ _ q (hy U) (hy V q)

theorem measureMap_lim {Θ} (sys : 𝔷.IsSys 𝔣 θ Θ) (l : 𝔷.X ⊔ S ≤ T) {θ' : ℕ → Sys F O} {a : 𝔸 _ T.LevelClassGroup} (h : IsLim (fun m => θ' m (Q m)) a) (y : R →+* O') [IsLocalHom y]
    (u : UltraRing O →+* O') [IsLocalHom u] (key : ∀ c : ℕ → ThetaCoefficientIndex F, (∀ m, (c m).S = Q m) → y (θ (𝔷.seq 𝔣 c)) = u (UltraRing.mk fun m => (c m).of (θ' m))) :
    measureRingMap u a = measureRingMap y (Θ T) := amap_eq_amap_of_co_eq fun U g k => by
  obtain ⟨s, e⟩ := (test hK st U).exists_seq g
  have c {R : Type} [CommRing R] [IsCNL R] (a : 𝔸 R T.LevelClassGroup) : co a U g k = co a U (cl _ _ (ofSeq p s)) k :=
    congrArg (fun q => ((Iwasawa.proj U a).coeff q).coeff k) e.symm
  have ker := test_ker hK st U
  generalize test hK st U = τ at ker
  rw [c, c, (h U (fun m => openKernel (τ.f m)) (fun t => ae_iff.2 ((τ.lim' hK t).mono fun m e => by rw [mem_openKernel, ker, e])) s).2]
  refine ((congrArg y <| sys ⟨T, U, _, k⟩ (fun m => ⟨Q m, openKernel (τ.f m), cl _ _ (ofAbsGaloisRat p (s m)), k⟩) l ⟨st, fun _ => rfl, fun t => ae_iff.2 ?_⟩).trans (key _ fun _ => rfl)).symm
  filter_upwards [τ.lim' hK t, τ.lim' hK s] with m a b
  simp only [ThetaCoefficientIndex.Mem]; rw [mem_openKernel, ker, map_div, map_div, a, b]; rfl

theorem mod_sup {X : F.Lev} (fx : ∀ w ∈ X, w.IsFixed) {S'} (ss : Stages S S') (l : X ⊔ S ≤ T) : ∀ᶠ m in NatHyperfilter, MC.Mod (X ⊔ S' m) (Q m) :=
  ((stages_mod hK (DeterminantLimit.stages_const hK fx) st (le_sup_left.trans l)).and (stages_mod hK ss st (le_sup_right.trans l))).mono fun _ h => ⟨sup_le h.1.1 h.2.1, h.1.2⟩
end

theorem krull [IsDomain O] [IsDiscreteValuationRing O] {u : O →+* O'} (inj : Function.Injective u) (e : ℕ) :
    ∃ d, ∀ a, u a ∈ maximalIdeal O' ^ (e + d) → a ∈ maximalIdeal O ^ e := by
  obtain ⟨t, m, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero e (IsDiscreteValuationRing.not_a_field O))
  obtain ⟨d, h⟩ : ∃ d : ℕ, u t ∉ maximalIdeal O' ^ d := not_forall.1 fun h => (map_ne_zero_iff u inj).2 ne
    ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O').ne_top).le (Ideal.mem_iInf.2 h))
  exact ⟨d, fun a k => Ideal.mem_of_dvd _ ((ValuationRing.dvd_total a t).resolve_left fun q =>
    h (Ideal.mem_of_dvd _ (map_dvd u q) (Ideal.pow_le_pow_right le_add_self k))) m⟩

variable (𝔷 𝔣 θ) in
def Bounded : Prop := ∃ N : ℕ → ℕ, ∀ e c, 𝔷.IsSeq S c → (∀ᶠ m in NatHyperfilter, (c m).k + N e < 0 ∧ ∀ a : (c m).S.LevelClassGroup, a ^ p ^ e ∈ (c m).U) → θ (𝔷.seq 𝔣 c) ∈ maximalIdeal R ^ e

theorem Bounded.limit [IsDomain O] [IsDiscreteValuationRing O] (b : Bounded 𝔣 θ 𝔷) (fx : ∀ w ∈ 𝔷.X, w.IsFixed) (st : Stages S Q) {Θ} (sys : 𝔷.IsSys 𝔣 θ Θ) {θ' : ℕ → Sys F O}
    (y : R →+* O') [IsLocalHom y] (u : UltraRing O →+* O') [IsLocalHom u] (inj : Function.Injective u)
    (key : ∀ c : ℕ → ThetaCoefficientIndex F, (∀ᶠ m in NatHyperfilter, MC.Mod (𝔷.X ⊔ Q m) (c m).S) → y (θ (𝔷.seq 𝔣 c)) = u (UltraRing.mk fun m => (c m).of (θ' m))) (T) (l : 𝔷.X ⊔ S ≤ T) :
    ∃ a, (∃ T', Stages T T' ∧ IsLim (fun m => θ' m (T' m)) a) ∧ measureRingMap u a = measureRingMap y (Θ T) := by
  have hK := Th.fixedField 𝔫
  obtain ⟨T', tt⟩ := DeterminantLimit.exists_stages hK T
  have md := mod_sup hK tt fx st l
  obtain ⟨N, b⟩ := b
  refine (exists_isLim hK tt (a' := fun m => θ' m (T' m)) fun e => ?_).imp fun a h =>
    ⟨⟨T', tt, h⟩, measureMap_lim hK tt sys l h y u fun c e => key c (by simpa only [e] using md)⟩
  obtain ⟨d, k⟩ := krull inj e
  refine ⟨-N (e + d), fun U hU => (DeterminantLimit.los (X := fun m => (T' m).LevelClassGroup × Set.Iio (-N (e + d) : ℤ))
    (P := fun m x => co (θ' m (T' m)) (U m) x.1 x.2 ∈ maximalIdeal O ^ e) fun x => ?_).mono fun m h g k l => h (g, ⟨k, l⟩)⟩
  let c (m) : ThetaCoefficientIndex F := ⟨T' m, U m, (x m).1, (x m).2⟩
  have := Ideal.mem_map_of_mem y (b (e + d) c (isSeq st md) (.of_forall fun m => ⟨lt_neg_iff_add_neg.1 (x m).2.2, fun a => by rw [pow_add, pow_mul']; exact hU m _⟩))
  rw [key c md, Ideal.map_pow] at this
  exact UltraRing.mk_mem_pow.1 (k _ (Ideal.pow_right_mono (map_maximalIdeal_le y) _ this))

local instance instIsCNLResidueField : IsCNL (ResidueField R) := isCNL_of_surjective_of_nontrivial _ residue_surjective
local instance instPCompleteResidueField_artinConjecture [PComplete p R] : PComplete p (ResidueField R) := .of_isNilpotent ⟨1, (pow_one _).trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R))⟩

variable (O) in
def ultraRingToCompletion : UltraRing O →+* OO O := algebraMap (UltraRing O) (UltraRing (UltraRing O))
instance : IsLocalHom (ultraRingToCompletion O) := inferInstanceAs (IsLocalHom (algebraMap (UltraRing O) (UltraRing (UltraRing O))))

variable {B : L.Base p} [B.Over F.G] [PComplete p R] [PComplete p O] {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Ground B F}

variable (R ι) in
theorem small_one (l : 𝔤.X ≤ T) : MC.Small T (1 : MatRep F.G ι R) :=
  .mono ⟨⟨PComplete.mem_maximalIdeal p R, fun i j => .const ((1 : Matrix ι ι R) i j), fun _ _ => rfl⟩, by simp, 𝔤.tame⟩ l

theorem small_residue {x : MatRep F.G ι R} (h : MC.Small T x) : x.map (residue R) = 1 := MonoidHom.ext fun g =>
  ((RingHom.sub_mem_ker_iff ((residue R).mapMatrix (m := ι))).1 (Matrix.ext fun i k => (residue_eq_zero_iff _).2 (h.one g i k))).trans (map_one _)

theorem one_map (f : R →+* O) : MatRep.map (1 : MatRep F.G ι R) f = 1 := MonoidHom.comp_one _

theorem tw_one (a : 𝔸 R T.LevelClassGroup) : tw (T.desc (1 : F.G →* Rˣ)) a = a := by
  rw [show T.desc (1 : F.G →* Rˣ) = 1 from MonoidHom.ext ((ArtinSoluble.toCl_surjective F.G T.set).forall.2 (T.desc_toCl (χ := 1) fun _ _ => rfl)), tw, MonoidHom.comp_one, one_mul]
  refine (RingHom.congr_fun (ArtinAllFields.Pt.ofChr_eq (y := RingHom.id (𝔸 R T.LevelClassGroup)) _ ⟨maximalIdeal _, inferInstance, PComplete.mem_maximalIdeal p _, fun g u => ?_⟩
    (fun _ => rfl) fun _ => rfl) a).symm
  simpa using u.map (Iwasawa.aug _ _)

theorem assoc_Xi {x : MatRep F.G ι R} (h : MC.Small T x) (t j) (f : R →+* O) [IsLocalHom f] (e : x.map f = 1) :
    Associated (measureRingMap f (Xi B t j x T)) (Xi B t (f.comp j) (1 : MatRep F.G ι O) T) := by
  obtain ⟨b, hb, k⟩ := Xi_map B t j h le_rfl f
  obtain ⟨u, hu, k⟩ := k T le_rfl
  rw [k, e]; exact associated_unit_mul_left _ _ ((hu.map _).mul (hb.map _))

theorem assoc_residue {a b : 𝔸 R T.LevelClassGroup} (h : Associated (measureRingMap (residue R) a) (measureRingMap (residue R) b)) :
    Associated (Iwasawa.mapCoeff _ (residue _) a) (Iwasawa.mapCoeff _ (residue _) b) := by
  have su : Function.Surjective (𝕆.map (residue R)) := fun x => by
    choose s hs z using fun a : ResidueField R => show ∃ r, residue R r = a ∧ (a = 0 → r = 0) from
      (eq_or_ne a 0).elim (fun e => ⟨0, e.symm, fun _ => rfl⟩) fun n => (residue_surjective a).imp fun _ h => ⟨h, (absurd · n)⟩
    obtain ⟨y, h⟩ := (𝕆.exists_iff (c := fun k => s (x.coeff k))).2 fun e => (𝕆.exists_iff.1 ⟨x, fun _ => rfl⟩ 1).mono fun k m => by
      rw [z _ (by simpa using m)]; exact zero_mem _
    exact ⟨y, 𝕆.ext fun k => by rw [𝕆.coeff_map, h, hs]⟩
  obtain ⟨g, e⟩ : ∃ g : _ →+* _, g.comp (𝕆.map (residue R)) = residue _ :=
    ⟨_, RingHom.liftOfSurjective_comp _ su ⟨residue _, (le_maximalIdeal (RingHom.ker_ne_top _)).trans ker_residue.ge⟩⟩
  simpa only [measureRingMap, Iwasawa.mapCoeff_mapCoeff, e] using h.map (Iwasawa.mapCoeff _ g)

variable [Algebra (OO W) R] [Ints p W]

variable (p W R) in
include p in
theorem local_alg : IsLocalHom (algebraMap (OO W) R) := by
  obtain ⟨_, _, _, -, p0⟩ := Interpolation₂.PointDensity.facts p W
  exact ⟨fun x u => by_contra fun m => (Ints.dvd_pow p0 (b := x) m).elim fun k d =>
    PComplete.mem_maximalIdeal p R (isUnit_of_dvd_unit (by simpa using map_dvd (algebraMap _ R) d) (u.pow k))⟩

variable (𝔷 𝔣 θ 𝔤) in
def Residual : Prop := ∃ Θ₀ : Sys F W, IsSelmer B 𝔤.t Ints.unr 𝔤.X 𝔤.X (1 : MatRep F.G (Fin (n + 1)) W) Θ₀ ∧
  ∀ c, 𝔷.IsSeq S c → θ (𝔷.seq 𝔣 c) - algebraMap (OO W) R (ultraLimitHom W fun i => (c i.2).of Θ₀) ∈ maximalIdeal R

theorem Residual.associated (h : Residual 𝔣 θ 𝔷 𝔤) (hX : 𝔷.X = 𝔤.X) {Θ} (sys : 𝔷.IsSys 𝔣 θ Θ) (l : 𝔤.X ⊔ S ≤ T) {x : MatRep F.G (Fin (n + 1)) R} (sm : MC.Small T x) :
    Associated (Iwasawa.mapCoeff _ (residue _) (Θ T)) (Iwasawa.mapCoeff _ (residue _) (Xi B 𝔤.t ((MC.const W R).comp Ints.unr) x T)) := by
  have hK := 𝔤.field
  have := local_alg p W R
  obtain ⟨Θ₀, ⟨b, hb, sel⟩, h⟩ := h
  obtain ⟨T', tt⟩ := DeterminantLimit.exists_stages hK T
  obtain ⟨Q, st⟩ := DeterminantLimit.exists_stages hK S
  have md := mod_sup hK tt 𝔤.fixed st l
  have md' : ∀ᶠ m in NatHyperfilter, MC.Mod 𝔤.X (T' m) := md.mono fun _ h => ⟨le_sup_left.trans h.1, h.2⟩
  have s1 := small_one W (Fin (n + 1)) (le_sup_left.trans l)
  choose! u hu sel using sel
  obtain ⟨v, l1, hv⟩ := exists_isLim_inc hK tt fun m => u (T' m)
  obtain ⟨w, hw, l3⟩ := isLim_Xi B 𝔤.t Ints.unr hK tt (x' := fun _ => 1) s1 (md'.mono fun _ h => small_one W _ h.1) (fun s i k e =>
    (DeterminantLimit.ae_iff.1 (DeterminantLimit.ofSeq_mem hK (s := s))).mono fun m h => by simp [MatRep.extZero, h]) (.of_forall fun _ _ => rfl) (small_one W _ (le_refl 𝔤.X)) 𝔤.fixed
  have lim := DeterminantLimit.lim_congr hK tt (DeterminantLimit.lim_mul hK tt (DeterminantLimit.lim_mul hK tt l1 (DeterminantLimit.lim_glob hK tt 𝔤.fixed (le_sup_left.trans l) b)) l3) (md'.mono fun m h => (sel _ h).symm)
  let j := (residue R).comp ((algebraMap (OO W) R).comp (ultraRingToCompletion W))
  refine assoc_residue (.trans ?_ (assoc_Xi sm _ _ _ (small_residue sm)).symm)
  rw [← measureMap_lim hK tt sys (hX ▸ l) (θ' := fun _ => Θ₀) lim (residue R) j fun c e => Ideal.Quotient.eq.2 (h c (isSeq st (by simpa only [e, hX] using md))), ← mul_assoc]
  refine ((associated_unit_mul_left _ _ ((((hv.2 (md'.mono fun _ => hu _)).map _).mul ((hb.map _).map _)).mul (hw.map _))).map (measureRingMap j)).trans ?_
  rw [measureRingMap_measureRingMap]; exact assoc_Xi s1 _ _ _ (one_map _)

theorem Residual.selmerMod (h : Residual 𝔣 θ 𝔷 𝔤) (hX : 𝔷.X = 𝔤.X) (st : Stages S Q) {θ' : ℕ → Sys F O} (y : R →+* O') [IsLocalHom y] (u : UltraRing O →+* O')
    (f : W →+* O) [IsLocalHom f] (hf : ∀ c : ℕ → W, y (algebraMap _ R (ultraLimitHom W fun i => c i.2)) = u (UltraRing.mk (f ∘ c)))
    (key : ∀ c : ℕ → ThetaCoefficientIndex F, (∀ᶠ m in NatHyperfilter, MC.Mod (𝔷.X ⊔ Q m) (c m).S) → y (θ (𝔷.seq 𝔣 c)) = u (UltraRing.mk fun m => (c m).of (θ' m))) :
    ∀ᶠ m in NatHyperfilter, ∀ x : MatRep F.G (Fin (n + 1)) O, MC.Small (𝔤.X ⊔ Q m) x → SelmerMod B 𝔤.t (f.comp Ints.unr) 𝔤.X (𝔤.X ⊔ Q m) x (θ' m) (maximalIdeal O) := by
  obtain ⟨Θ₀, sel, h⟩ := h
  have (m : ℕ) : Nonempty {c : ThetaCoefficientIndex F // MC.Mod (𝔤.X ⊔ Q m) c.S} := ⟨⟨𝔤.X ⊔ Q m, ⊤, 1, 0⟩, le_rfl, fun w h => Or.elim h (𝔤.fixed w) (DeterminantLimit.stage_fixed st m w)⟩
  have k : ∀ᶠ m in NatHyperfilter, ∀ c : {c : ThetaCoefficientIndex F // MC.Mod (𝔤.X ⊔ Q m) c.S}, c.1.of (θ' m) - f (c.1.of Θ₀) ∈ maximalIdeal O := DeterminantLimit.los fun c => by
    have md : ∀ᶠ m in NatHyperfilter, MC.Mod (𝔷.X ⊔ Q m) (c m).1.S := .of_forall fun m => by rw [hX]; exact (c m).2
    have := map_nonunit y _ (h _ (isSeq st md))
    rw [map_sub, key _ md, hf fun m => (c m).1.of Θ₀, ← map_sub, ← map_sub] at this
    exact UltraRing.mk_mem_maximalIdeal.1 fun n => this (n.map u)
  obtain ⟨b, hb, sel⟩ := selmer_map ((residue O).comp f) (small_one W _ (le_refl 𝔤.X)) le_rfl sel
  refine k.mono fun m k x sm => ⟨ResidueField O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstanceAs (IsLocalHom (residue O)),
    LinearMap.id (M := ResidueField O), rfl, b, hb, fun T md => ?_⟩
  have := sel T ⟨le_sup_left.trans md.1, md.2⟩
  beta_reduce at this
  rwa [one_map, ← small_residue sm, ← amap_eq_amap_of_co_eq (f := residue O) (f' := (residue O).comp f) (a := θ' m T) (b := Θ₀ T) fun U g i => Ideal.Quotient.eq.2 (k ⟨⟨T, U, g, i⟩, md⟩)] at this

variable {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (gr : 𝔨.IsGround n 𝔤)
include gr

theorem X_eq : 𝔬.X = 𝔤.X := SetLike.ext fun w => (𝔬.mem_X w).trans (gr.mem_X w).symm

theorem selmer_pow [Fits p W] {κ : 𝔸 W (wildLev F).H} (hκ : IsUnit κ) :
    IsSelmer B 𝔤.t Ints.unr 𝔤.X 𝔤.X (1 : MatRep F.G (Fin (n + 1)) W) fun T => glob _ T κ * 𝔬.one W T ^ (n + 1) := by
  have h := 𝔬.isSelmer_one (W := W)
  rw [X_eq 𝔬 gr, ← gr.t] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := Xi_prod B 𝔤.t Ints.unr (small_one W (Fin (n + 1)) (le_refl 𝔤.X)) le_rfl (fun _ => 1)
    (fun _ => by convert small_one W Unit (le_refl 𝔤.X); ext; simp) (fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩) (by simp [Matrix.charpoly_one])
  refine ⟨Iwasawa.push _ ((wildLev F).mapH 𝔤.X le_rfl) κ * a ^ (n + 1) * b, ((hκ.map _).mul (ha.pow _)).mul hb, fun T m => ?_⟩
  obtain ⟨u, hu, h⟩ := h T m
  obtain ⟨v, hv, k⟩ := k T m.1
  simp only [tw_one, Fin.prod_const] at k
  refine ⟨u ^ (n + 1) * v, (hu.pow _).mul hv, ?_⟩
  have : glob 𝔤.X T (Iwasawa.push _ ((wildLev F).mapH 𝔤.X le_rfl) κ) = glob _ T κ :=
    (Iwasawa.push_push ..).trans (congrArg (Iwasawa.push _ · κ) (ContinuousMonoidHom.ext fun x =>
      congrArg T.art (Fld.Lev.levelNormHom_levelNormHom (S := T) (S' := 𝔤.X) (S'' := wildLev F) le_rfl le_rfl (fun w h => (gr.mem_X w).2 ⟨p, by simp, h.1⟩) x)))
  simp only [h, mul_pow, k, RingHom.map_mul, RingHom.map_pow, this]; ac_rfl

theorem residual [Fits p W] {κ : 𝔸 W (wildLev F).H} (hκ : IsUnit κ) (sp : 𝔬.Splits 𝔣 κ (maximalIdeal R) 1 θ)
    (res : ∀ r : R, ∃ c : OO W, r - algebraMap _ R c ∈ maximalIdeal R) : Residual 𝔣 θ 𝔬.patchedTheta 𝔤 := by
  refine ⟨_, selmer_pow 𝔬 gr hκ, fun c hc => ?_⟩
  obtain ⟨ρ, _, hρ⟩ : ∃ ρ : OO W →+* OO (ResidueField W), IsLocalHom ρ ∧ ∀ c, ρ (ultraLimitHom W c) = ultraLimitHom _ (residue W ∘ c) :=
    ⟨UltraRing.map (UltraRing.map (residue W)), inferInstanceAs (IsLocalHom (UltraRing.map (UltraRing.map (residue W)))), fun _ => rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z : _ →+* _, z.comp ((residue R).comp (algebraMap (OO W) R)) = ρ := by
    refine ⟨_, RingHom.liftOfSurjective_comp _ (residue_surjective.forall.2 fun r => (res r).imp fun _ h => (Ideal.Quotient.eq.2 h).symm) ⟨ρ, fun a m => ?_⟩⟩
    have := map_nonunit ρ a (le_maximalIdeal (RingHom.ker_ne_top _) m)
    rwa [Fr.max_eq, maximalIdeal_eq_bot, Ideal.map_bot] at this
  obtain ⟨Q, st⟩ := DeterminantLimit.exists_stages 𝔤.field S
  have := sp (ResidueField W) (residue W) (z.comp (residue R)) (fun _ _ => 1) Q (.of_surjective _ residue_surjective) inferInstance
    (fun r m => (congrArg z ((residue_eq_zero_iff r).2 m)).trans z.map_zero) hρ st (.of_forall fun _ _ => ⟨fun _ _ => rfl, by simp, fun _ _ _ _ => rfl⟩)
    (fun _ _ _ _ => (RingHom.map_one _).trans (ultraLimitHom _).map_one.symm) c hc
  simp only [tw_one, Fin.prod_const, ← amap_glob_comm, ← RingHom.map_pow, ← RingHom.map_mul, ThetaCoefficientIndex.of, coeff_measureRingMap_apply] at this
  exact Ideal.Quotient.eq.1 (z.injective (this.trans (hρ _).symm))

end ArtinAllFields.EF.MC.Interpolation₂
