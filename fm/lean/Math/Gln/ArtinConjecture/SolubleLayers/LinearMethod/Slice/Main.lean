import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.MatrixKernel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Exponent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ConstantGauge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.KernelTranspose
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

def Meas.Fits (M : Meas X) (𝒯 : LagrangianBundles.Tower D X.Λ) : Prop := ∀ (S : LagrangianBundles.Lev D) (T : SliceModulus D) (h : S.S ⊆ T.S) (L : D.Layer) (sf : L.Safe) Q,
  D.R ⊆ S.S → L.Splits Q → UnramOutside D.K L.U T.S → ∀ (K : Type) [Field K] (j : _ →+* K), Injective j → ∀ t,
  letI x : Pt X K := ⟨T, j.comp (proj X h)⟩
  (∃ c ≠ 0, ∀ J, j ((𝒯.F S).lay L Q t J) =
    c * (M.sys t false (.of (lay sf))).kurihara₂ (x.tw.res L.le_K) (fun z : L.Places Q => L.marked z.1 z.2) J) ∧
  (L.Abelian → ∀ b (η : L.Gal →* K) (k : ℕ), (∀ g, η g ^ p ^ k = 1) → ∃ c, ∀ J,
    ∑ g, j ((𝒯.F S).blk L Q t J g) * (η g * (L.branchGal b g : ℤ)) =
      c * (M.sys t b .K).kurihara₂ (x.tw.mul (ofGal L η)) (fun q : Q => q.1.toMarked) J)

namespace SliceMainTheorem
variable (X) in
theorem of_gen {S : LagrangianBundles.Lev D} (T₀ : SliceModulus D) {F : LagrangianBundles.Forms D.toR (S.edge.𝔸 X.Λ)} {N 𝓒} (H : ∀ (y : Gen X) (c : y.Covers S) (j : _ →+* y.Ω), T₀ ≤ y.x.T →
    y.x.Anti → Injective j → j.comp (proj X c.le) = y.V.inc.comp y.x.f → (F.map j).Liftable N 𝓒)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Uncountable Ω] (j : _ →+* Ω) (hj : Injective j) : (F.map j).Liftable N 𝓒 := by
  obtain ⟨T₁, h, -⟩ := exists_sliceModulus_unramOutside S ⟨D.K, .inl rfl⟩
  obtain ⟨T, l₀, l₁⟩ := exists_ge_ge T₀ T₁
  have le : S.S ⊆ T.S := h.trans l₁
  have inj : Injective (j.comp (algebraMap X.Λ _)) := fun a b e => by
    have k : Injective (algebraMap (Iwasawa X.Λ (D.T S.S)) (S.edge.𝔸 X.Λ)) := by apply Edge.algebraMap_injective
    simpa using congrArg (Iwasawa.aug X.Λ (D.T S.S)) (@k (algebraMap _ _ a) (algebraMap _ _ b) (hj e))
  obtain ⟨_, ax⟩ := isPrime_axis (X := X) S.edge
  obtain ⟨V, g, rfl, rd⟩ := exists_val j _ (((RingHom.injective_iff_ker_eq_bot j).1 hj).trans_le bot_le) ax
  have co (a) : (Pt.tw ⟨T, g.comp (proj X le)⟩).coef a = g (algebraMap _ _ a) := by
    simp only [KuriharaNumbers.BoundaryTwist.coef, KuriharaNumbers.BoundaryTwist.iwasawaTwist, RingHom.comp_apply, proj, Edge.map_algebraMap, Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]; rfl
  exact H ⟨Ω, V, ⟨T, g.comp (proj X le)⟩, fun a b e => inj (congrArg V.inc ((co a).symm.trans (e.trans (co b)))), fun a => by rw [co, rd, ← Ideal.mem_comap, ax]⟩
    ⟨le, fun a e => (map_eq_zero_iff _ hj).1 (congrArg V.inc e), fun a => (rd _).1⟩ _ l₀ ⟨S, le, g, rfl⟩ hj (RingHom.comp_assoc ..)

theorem res_self {L : LimitField p} [D.B.Over L.toSubgroup] (x : KuriharaNumbers.BoundaryTwist D.B L X.Λ O) : x.res le_rfl = x := by
  have key {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {φ} (h : E.IsHom E φ) (e : φ = .id G) (f : _ →+* O) :
      f.comp (Edge.map h (.id X.Λ)) = f := by subst e; exact RingHom.ext fun a => congrArg f (Edge.map_id_injective X.Λ h (by rw [Edge.map_map (h := h) (f := .id _) h _ h a]; simp only [RingHom.id_comp]; rfl))
  exact congrArg (KuriharaNumbers.BoundaryTwist.mk x.T) (key _ (DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun g => by
    have := Cl.map_cl (le_refl L.toSubgroup) (subset_refl x.T.S) g.2
    rwa [cl_coe] at this)) x.f)

variable (hM : M.Laws) {y : Gen X} (r : M.Reg y.x)
include hM r
theorem exists_kurihara_eq_mul {b L η} {W : ι → PlaceAboveAuxiliaryPrime D} (h : At b L y.x η W) (t) {z : ι → Marked p} (m : ∀ i, (W i).mark L.U = z i) (e : ∀ i, η (z i).φ = 1)
    {x} (hx : (y.x.map y.V.inc).to L (y.V.inc ∘ η) = x) : ∃ c ≠ 0, ∀ J, (M.sys t b L).kurihara₂ x z J = c * y.V.inc (M.A t b L y.x η W J) := by
  obtain rfl : (fun i => (W i).mark L.U) = z := funext m
  obtain rfl : (y.x.to L η).map y.V.inc = x := (KuriharaNumbers.BoundaryTwist.mul_map (x := y.x.tw.res L.le_K) h.fin _).trans hx
  have u := hM.isUnit r t h
  exact ⟨_, (u.map y.V.inc).ne_zero, fun J => by
    rw [(hM.through y.near h t e).kuriharaNumber_map, hM.A_eq y.near h t e, KuriharaNumbers.Sys.poly, ← map_mul, Ring.mul_inverse_cancel_left _ _ u]; rfl⟩

variable (an : y.x.Anti) {L : D.Layer} (sf : L.Safe) (sp : L.Splits Q) (un : UnramOutside D.K L.U y.x.T.S) (t : Bool)
include an sf sp un
theorem kur_layer_eq_mul_AL : ∃ c ≠ 0, ∀ J, (M.sys t false (.of (lay sf))).kurihara₂ ((y.x.map y.V.inc).tw.res L.le_K) (fun z : L.Places Q => L.marked z.1 z.2) J =
    c * y.V.inc (M.LayerPolynomials (lay sf) y.x Q t J) :=
  exists_kurihara_eq_mul hM r (at_L (L := lay sf) ⟨sp.1, sp.2⟩ (an.thru Q) un) t (fun z => PlaceAboveAuxiliaryPrime.mark_of_split fun g h => by
    let a := L.lift z.2
    simpa [mul_assoc] using L.conj_mem a (D.setting_le_conjugationFixedField a.2) _ (sp.split _ z.1.2 (x := (a : 𝔾 p)⁻¹ * g * (a : 𝔾 p))
      ⟨show _ • z.1.1.w = _ by rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact h.1, mul_mem (mul_mem a⁻¹.2 h.2) a.2⟩)) (fun _ => rfl) (KuriharaNumbers.BoundaryTwist.mul_one _)

theorem kur_baseField_twist_eq_mul_A (b) {ν : L.Gal →* y.V.O} {k : ℕ} (pw : ∀ g, ν g ^ p ^ k = 1) : ∃ c ≠ 0, ∀ J,
    (M.sys t b .K).kurihara₂ ((y.x.map y.V.inc).tw.mul (ofGal L (y.V.inc.toMonoidHom.comp ν))) (fun q : Q => q.1.toMarked) J =
      c * y.V.inc (M.A t b .K y.x (ofGal L ν) (lnK Q) J) := by
  have ap {g} (h : g ∈ D.K) : ofGal L ν g = ν (L.toGal ⟨g, h⟩) := dif_pos h
  have one {g} (h : g ∈ L.U) : ofGal L ν g = 1 := by rw [ap (L.le_K h), L.toGal_eq_one.2 h, map_one]
  have h : At b .K y.x (ofGal L ν) (lnK Q) := { at_K (L := lay sf) ⟨sp.1, sp.2⟩ (an.thru Q) b with
    fin := KuriharaNumbers.KuriharaLevel.isFin_of (k := k) (fun g a h b => by rw [ap a, ap b, ap (mul_mem a b), ← map_mul]; rfl) (fun g a => by rw [ap a, pw]) L.U
      (fun _ _ => one) fun w n g a b => one (un w n ⟨a, b⟩) }
  exact exists_kurihara_eq_mul hM r h t (fun q => (PlaceAboveAuxiliaryPrime.mark_of_split inf_le_right).trans (one_smul (𝔾 p) _)) (fun q => one ((q.1.split_iff L).1 (sp.split _ q.2)))
    (congrArg₂ KuriharaNumbers.BoundaryTwist.mul (res_self _) (funext fun g => by classical exact apply_dite y.V.inc ..))
end SliceMainTheorem

set_option maxHeartbeats 800000 in
theorem Meas.Laws.liftable (hM : M.Laws) (am : M.Ample) (pu : M.Pure) {𝒯} (f : M.Fits 𝒯) : 𝒯.Liftable := by
  choose N hN using fun L : D.Layer => exists_rigid (p := p) (rk D.toR D.K) L.Gal
  refine ⟨fun L => N L + G.enough (rk D.toR D.K) + GaugeRigidity.large (Fintype.card L.Gal), fun 𝓒 => ?_⟩
  let C := 𝓒.preimage (fun c : Case D.toR => (c.L, c.Q)) (by rintro ⟨⟩ - ⟨⟩ -; simp)
  obtain ⟨C', ex⟩ := hM.eventually_hasExp am C
  obtain ⟨U, u, u'⟩ := exists_ge_ge C C'
  obtain ⟨S₀, T₀, ev⟩ := eventually_big.1 (ex.and ((hM.eventually_solves am pu U).and ((hM.eventually_reg am).and
    (C.eventually_all.2 fun c _ => eventually_unram X (lay c.safe)))))
  obtain ⟨S₁, hR, -⟩ := T₀.exists_lev
  filter_upwards [Filter.eventually_ge_atTop S₀, Filter.eventually_ge_atTop S₁] with S l₀ l₁
  refine SliceMainTheorem.of_gen X T₀ fun y cv j le an hj e => ?_
  obtain ⟨ex, so, reg, un⟩ := ev y (cv.mono l₀) le
  obtain ⟨P, so⟩ := so an
  obtain ⟨m, hm, ex⟩ := ex an P fun c h => (so c (u' h)).1
  obtain ⟨lam, hl⟩ : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm))
  refine SliceMainTheorem.liftable (P := P) (lam := lam) fun L Q c sf sp => ?_
  replace c : ⟨L, Q, sf, sp⟩ ∈ C := Finset.mem_preimage.2 c
  have fit := f S y.x.T cv.le L sf Q (hR.trans l₁) sp (un _ c) y.Ω j hj
  rw [e] at fit
  obtain ⟨s, rs⟩ := so _ (u c)
  have ly (t) : ∃ a ≠ 0, ∀ J, ((𝒯.F S).map j).lay L Q t J = a * pminor (L.on Q (P t L)) J := by
    obtain ⟨a, a0, ha⟩ := (fit t).1
    obtain ⟨b, b0, hb⟩ := SliceMainTheorem.kur_layer_eq_mul_AL hM reg an sf sp (un _ c) t
    exact ⟨a * b, mul_ne_zero a0 b0, fun J => (ha J).trans ((congrArg (a * ·) (hb J)).trans (by rw [s.poly t, mul_assoc]; rfl))⟩
  choose a a0 ha using ly
  refine ⟨s.1, fun t J => by rw [ha, ha]; simp, fun ab t η => ?_, fun big => ?_⟩
  · obtain ⟨b, ν, k, pw, e, e'⟩ := SliceMainTheorem.exists_branch y.V.O hl η
    have pm (g) : (ν ^ m) g ^ p ^ k = 1 := by rw [MonoidHom.pow_apply, pow_right_comm, pw, one_pow]
    obtain ⟨a, ha⟩ := (fit t).2 ab b (y.V.inc.toMonoidHom.comp (ν ^ m)) k fun g => congrArg Subtype.val (pm g)
    obtain ⟨d, -, hd⟩ := SliceMainTheorem.kur_baseField_twist_eq_mul_A hM reg an sf sp (un _ c) t b pm
    refine ⟨a * d, fun J => ?_⟩
    simp only [e']
    rw [show ⇑η = _ from funext e, ex _ c ab t b ν k pw, mul_assoc, show ofGal L ν ^ m = ofGal L ⇑(ν ^ m) from funext fun g => by simp [ofGal]]
    exact (ha J).trans (congrArg (a * ·) (hd J))
  obtain ⟨S, r⟩ := rs (by dsimp only at big ⊢; omega) (by dsimp only at big ⊢; omega)
  rw [SliceMainTheorem.r_eq]
  exact hN L _ _ Q S _ _ _ L.cGal _ (by simp only [Fintype.card_coe] at big ⊢; omega) r ((SliceMainTheorem.rank_le s.1).trans_eq (SliceMainTheorem.r_eq L)) L.cGal_cGal s.skew
    fun t => by rw [ha]; simpa using a0 t

end ArtinSoluble.L.SliceTheory
