import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Evaluation
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}

open Topology
open scoped Pointwise

namespace Pol

variable {k : DworkFamily.St.Fld} [NumberField k] {v v' : QPlace} {π : Z.Form} {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {g : GQ}

theorem place_eq_iff_exists_smul₂ : pl k v = pl k v' ↔ ∃ h ∈ k.fixingSubgroup, h • v' = v := eq_comm.trans (ArtinSoluble.C.Zeta.place_eq_iff_exists_smul (F := k))

theorem of_fixed (h : pl k (g • v) = pl k v) : ∃ h ∈ k.fixingSubgroup, h * g ∈ v.D :=
  (place_eq_iff_exists_smul₂.1 h.symm).imp fun _ e => ⟨e.1, (mul_smul _ g v).trans e.2⟩

theorem frob_sq (nm : ∀ h, g * h * g⁻¹ ∈ k.fixingSubgroup ↔ h ∈ k.fixingSubgroup) (ne : g ∉ k.fixingSubgroup) (sq : g * g ∈ k.fixingSubgroup)
    (hI : v.I ≤ k.fixingSubgroup) (h : pl k (g • v) = pl k v) {f} (hf : v.IsFrob f) :
    ∃ h ∈ k.fixingSubgroup, f ^ Z.resDeg k.fixingSubgroup v = (g * h) ^ 2 := by
  obtain ⟨h, hh, d⟩ := of_fixed h
  have fm := frob_mem hf hI
  have o := k.fixingSubgroup_isOpen
  generalize k.fixingSubgroup = H at *
  have := H.quotient_finite_of_isOpen o
  have := H.finiteIndex_of_finite_quotient
  have pos := Nat.pos_of_dvd_of_pos ((fm _).1 (H.normalCore_le (H.normalCore.pow_index_mem f))) Subgroup.FiniteIndex.index_ne_zero.bot_lt
  generalize Z.resDeg H v = r at *
  obtain ⟨j, i, hi, e⟩ := hf.generates (H.normalCore.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen o))) d
  have m : g⁻¹ * f ^ j ∈ H := by
    simpa [mul_assoc] using mul_mem (mul_mem ((nm (g⁻¹ * h * g)).1 (by simpa [mul_assoc]))
      (H.normalCore_le ((QuotientGroup.eq (b := f ^ j * i)).1 e))) (inv_mem (hI hi))
  rw [← j.mod_add_div r, pow_add, ← mul_assoc, mul_mem_cancel_right ((fm _).2 (dvd_mul_right ..))] at m
  have lt := j.mod_lt pos
  generalize j % r = j at *
  refine ⟨_, m, ?_⟩
  have j0 : j ≠ 0 := by rintro rfl; simp [ne] at m
  rw [mul_inv_cancel_left, pow_two, ← pow_add, Nat.eq_of_dvd_of_lt_two_mul (a := j + j) (b := r) (by omega) ((fm _).1 ?_) (by omega)]
  simpa [mul_assoc, pow_add] using mul_mem (mul_mem ((nm _).2 m) sq) m

theorem coeff_card (a : Multiset ℂ) : (Z.ofRoots a).coeff a.card = (a.map (-·)).prod := by
  have := coeff_multiset_prod_of_natDegree_le (a.map fun x => (1 - Polynomial.C x * .X : Polynomial ℂ)) 1
    (Multiset.forall_mem_map_iff.2 fun _ _ => by compute_degree)
  rw [Multiset.card_map, mul_one, Multiset.map_map] at this
  exact this.trans (congrArg _ (Multiset.map_congr rfl fun x _ => (Polynomial.coeff_sub _ _ 1).trans (by simp [Polynomial.coeff_one])))

instance instNonemptyWDOfNatNat (x : LocalCorrespondence.LF) : Nonempty (LocalCorrespondence.WD x 1) :=
  ⟨1, 0, by simp, .zero, by simp, fun _ => by rw [MonoidHom.one_apply, Matrix.mulVecLin_one]; exact Module.End.isSemisimple_id⟩

theorem choose_bad {α : Type} {l : Filter α} {P Q : ℕ → α → Prop} (h : ∀ m, ∀ᶠ v in l, P m v) (b : ¬ ∀ᶠ m in NatHyperfilter, ∀ᶠ v in l, Q m v) :
    ∃ v : ℕ → α, (∀ m, P m (v m)) ∧ ∀ᶠ m in NatHyperfilter, ¬ Q m (v m) := by
  have : l.NeBot := ⟨by rintro rfl; simp at b⟩
  have : ∀ m, ∃ v, P m v ∧ (Q m v → ∀ᶠ v in l, Q m v) := fun m => (em (∀ᶠ v in l, Q m v)).elim
    (fun q => (h m).exists.imp fun _ a => ⟨a, fun _ => q⟩) fun q => ((h m).and_frequently (not_eventually.1 q)).exists.imp fun _ a => ⟨a.1, a.2.elim⟩
  choose v a c using this
  exact ⟨v, a, (Ultrafilter.eventually_not.2 b).mono fun m => mt (c m)⟩

variable (hM : AuxiliaryFamilyStatements)

theorem rank_eq_and_isCuspForm_and_place_eq_iff (h : π.IsUnitaryFormOf φ) : π.N = n ∧ RamanujanSelberg.IsCuspForm φ ∧ ∀ v v', π.pl v = π.pl v' ↔ pl k v = pl k v' := by
  obtain ⟨_, cu, _, _, _, _, rfl⟩ := h; exact ⟨rfl, cu, fun _ _ => .rfl⟩

include hM

theorem of_sat (h : π.IsUnitaryFormOf φ) {a} (s : ArtinGalois.Fam.SatAt (pl k v) φ a) : π.Unr v ∧ a.card = n := by
  obtain ⟨V, hV⟩ := π.exists_isPar (π.pl v)
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl k v))
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := id hV
  obtain ⟨u, e⟩ := (((hM.ins.smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 s
  exact ⟨⟨V, hV, u⟩, e Φ hΦ ▸ IsAlgClosed.card_roots_eq_natDegree.trans ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin n))⟩

theorem dual (h : π.IsUnitaryFormOf φ) (P : ArtinGalois.Fam.Polar B g φ) {c : GQ} (hc : c * g⁻¹ ∈ k.fixingSubgroup) : ∀ᶠ v in Z.almostAll, ∃ a : Multiset ℂ,
    a.card = n ∧ π.euler (π.pl v) = Z.ofRoots a ∧ π.euler (π.pl (c • v)) = Z.ofRoots (a.map (·⁻¹)) := by
  obtain ⟨-, sp, e⟩ := euler_sat hM h
  filter_upwards [(tendsto_place_cofinite k).eventually (P.1.and sp)] with v ⟨d, a, s⟩
  refine ⟨a, (of_sat hM h (satAt (rank_eq_and_isCuspForm_and_place_eq_iff h).2.1 sp s)).2, e _ _ s, e _ _ ?_⟩
  rw [(place_eq_iff_exists_smul₂ (v := c • v) (v' := g • v)).2 ⟨_, hc, by simp [mul_smul]⟩]
  exact d v.ideal _ a ⟨v.isMaximal, rfl⟩ ⟨(g • v).isMaximal, rfl⟩ s

omit hM in
theorem off_of_fixed (b : Bz.Fits) (hF : g ∈ Gal G.D.F) (hE : g ∉ Gal B.E) (h : pl G.D.K (g • v) = pl _ v) (n) :
    ¬ G.D.LiesAbovePlaceSet₂ (↑G.D.S0 ∪ G.D.AuxiliaryPlaceSet₂ n) (pl _ v) := by
  obtain ⟨h, hh, d⟩ := of_fixed h
  have le : Gal G.D.K ≤ Gal B.E := IntermediateField.fixingSubgroup_le G.D.hEK
  rw [← mul_mem_cancel_left (le hh)] at hE
  rw [in_place_iff_place_mem, Datum.AuxiliaryPlaceSet₂]
  rintro (m | m)
  · exact hE (b.E.le (Bz.split v ((Nat.prime_dvd_prime_iff_eq v.char_prime Fact.out).1 ((v.natCast_mem_iff _).1 ((s0p G).1 m))) d))
  · obtain ⟨-, i, e⟩ := (Set.mem_ite_empty_left ..).1 m
    exact hE (le (G.D.q_splitsCompletely i n v.ideal v.isMaximal (congrArg (·.asIdeal) e.symm)
      ⟨congrArg QPlace.ideal d, mul_mem (IntermediateField.fixingSubgroup_le G.D.hFK hh) hF⟩))

set_option maxHeartbeats 800000 in
theorem forms (hF : FamilyTheorems) (b : Bz.Fits) (hX : X.IsClassicalPointFamily G.fam) (gF : g ∈ Gal G.D.F) (gE : g ∉ Gal B.E) (sq : g * g ∈ Gal G.D.K)
    {c' : ℕ → GQ} (hc : ∀ᶠ m in NatHyperfilter, g⁻¹ * c' m ∈ Gal G.D.K) {y} (hy : y ∈ X.pts) : ∀ᶠ m in NatHyperfilter, (X.π y m).Polarised (c' m) := by
  obtain ⟨χ, x, Fs, ext, ap, is⟩ := hX.forms y hy
  obtain ⟨ζ, cen, -⟩ := (hF.f8_2b _ _ _ _ _ G.fam).1
  have pol := (hF.f8_2c _ _ _ _ _ G.fam g G.A.ω ζ gF gE (by rwa [pow_two]) G.A.ωpm G.A.ωmul cen
    ((((hF.f10_1 _ _ _ _ _ G.seed).2 _ G.fam.can).2 G.fam).2.2 ζ cen) χ x Fs ap).mono fun _ => And.left
  have nm : ∀ a ∈ Gal G.D.F, ∀ h, a * h * a⁻¹ ∈ Gal G.D.K ↔ h ∈ Gal G.D.K := by
    have : ∀ a ∈ Gal G.D.F, ∀ h ∈ Gal G.D.K, a * h * a⁻¹ ∈ Gal G.D.K := fun a ha h hh z =>
      (congrArg a (hh ⟨_, G.fam.ok.2 _ (inv_mem ha) z z.2⟩)).trans (a.apply_symm_apply z)
    exact fun a ha h => ⟨fun m => by simpa [mul_assoc] using this _ (inv_mem ha) _ m, this a ha h⟩
  have le : Gal G.D.K ≤ Gal B.E := IntermediateField.fixingSubgroup_le G.D.hEK
  have cc : ∀ {c}, g⁻¹ * c ∈ Gal G.D.K → c ∈ Gal G.D.F ∧ c ∉ Gal B.E ∧ c * c ∈ Gal G.D.K ∧ c * g⁻¹ ∈ Gal G.D.K := fun {c} h => by
    have m := (nm g gF _).2 h
    rw [mul_inv_cancel_left] at m
    exact ⟨(mul_mem_cancel_left (inv_mem gF)).1 (IntermediateField.fixingSubgroup_le G.D.hFK h),
      fun e => gE (inv_mem_iff.1 ((mul_mem_cancel_right e).1 (le h))), by convert mul_mem (mul_mem m sq) h using 1; group, m⟩
  suffices ∀ᶠ m in NatHyperfilter, ∀ᶠ v in Z.almostAll, pl G.D.K (c' m • v) = pl _ v → ‖((X.π y m).H Bz.ι v).coeff B.p + 1‖ < min 1 ‖(2 : ℂ_[B.p])‖ by
    filter_upwards [this, is, pol, hc, ap.2.1.choose_spec.1] with m near is pol hc fm
    obtain ⟨cF, cE, csq, cg⟩ := cc hc
    obtain ⟨eN, -, ep⟩ := rank_eq_and_isCuspForm_and_place_eq_iff is
    have eG := (euler_sat hM is).1
    refine ⟨eG ▸ nm _ cF, eG ▸ csq, (dual hM is pol cg).mono fun _ ⟨a, h⟩ => ⟨a, h.2⟩, fun v e => ?_, ?_⟩
    · obtain ⟨-, ψ, h1, h2, a, s⟩ := fm.1.2.2.2.1 _ (off_of_fixed b cF cE ((ep _ _).1 e) m)
      exact (of_sat hM is ⟨ψ, h1, h2, s⟩).1
    filter_upwards [near, dual hM is pol cg] with v near ⟨a, ca, e1, e2⟩ e
    have inv : (Z.ofRoots (a.map (·⁻¹))).coeff (a.map (·⁻¹)).card = ((Z.ofRoots a).coeff a.card)⁻¹ := by
      rw [coeff_card, coeff_card, ← Multiset.prod_map_inv, Multiset.map_map]; simp only [Function.comp_def, inv_neg]
    specialize near ((ep _ _).1 e)
    rw [← e1, ← e2, e, Multiset.card_map, show a.card = B.p from ca] at inv
    rw [Z.Form.H, coeff_map] at near
    rw [show (X.π y m).N = B.p from eN]
    refine (self_eq_inv₀.1 inv).resolve_right ?_
    rintro (e | e) <;> norm_num [e] at near
  by_contra bad
  obtain ⟨⟨ρ, hρ⟩, fr⟩ := hM.frob _ _ _ _ _ G.fam χ x Fs ap
  have good : ∀ m, ∀ᶠ v in Z.almostAll, v.I ≤ G.D.K.fixingSubgroup ∧ ¬ G.D.LiesAbovePlaceSet₂ (↑G.D.S0 ∪ G.D.AuxiliaryPlaceSet₂ m) (pl _ v) := fun m => by
    simp only [in_place_iff_place_mem]
    exact (eventually_unr (G.D.K.fixingSubgroup_isOpen.mem_nhds (one_mem _))).and ((tendsto_place_cofinite _).eventually
      (G.D.S0.finite_toSet.union (t := G.D.AuxiliaryPlaceSet₂ m) (by unfold Datum.AuxiliaryPlaceSet₂; split_ifs <;> exact Set.toFinite _)).eventually_cofinite_notMem)
  obtain ⟨v, gd, bad⟩ := choose_bad good bad
  choose f hf using fun m => (v m).exists_isFrob
  have off : Off G.D fun m => pl _ (v m) := .of_forall fun m => (gd m).2
  have t := fr ρ hρ _ (fun m => (v m).ideal) (fun m => (f m)⁻¹ ^ Z.resDeg G.D.K.fixingSubgroup (v m)) off fun m =>
    ⟨⟨(v m).isMaximal, rfl⟩, by rw [inv_pow]; exact inv_mem ((frob_mem (hf m) (gd m).1 _).2 dvd_rfl), by
      have := frob_pow (hf m) (Z.resDeg G.D.K.fixingSubgroup (v m))
      rwa [← absNorm_place, ← qN_eq_absNorm_pl] at this⟩
  have one := tendsto_nhds_unique_of_eventuallyEq t (tendsto_const_nhds (x := 1)) <| by
    filter_upwards [bad, hρ, pol, hc] with m bad hρ pol hc
    obtain ⟨cF, cE, csq, -⟩ := cc hc
    obtain ⟨h, hh, e⟩ := frob_sq (nm _ cF) (mt (@le _) cE) csq (gd m).1 (of_not_imp bad) (hf m)
    have := pol.2 _ hρ _ (mul_mem hc hh)
    rw [mul_assoc, mul_inv_cancel_left] at this
    rw [inv_pow, inv_inv, e, this]; rfl
  rw [Odd.neg_one_pow ⟨_, B.hp⟩, neg_one_mul, map_neg, neg_eq_iff_eq_neg] at one
  obtain ⟨lv, eH⟩ := hX.level v (fun m => pl _ (v m)) fun _ => rfl
  have lim := (X.euler y hy v (lv.2 off) G.D.N).add (Ultra.HasLim.const 1)
  rw [eH off, coeff_map, ext.1, one, map_neg, map_one, map_one, neg_add_cancel] at lim
  obtain ⟨m, a, b⟩ := (bad.and (lim.tendsto_norm.eventually_lt_const (u := min 1 ‖(2 : ℂ_[B.p])‖) (by simp))).exists
  exact a fun _ => b

omit hM in
theorem isSumAt (h : π.IsUnitaryFormOf φ) {ar ε r} (L : LocalCorrespondence.IsLocalLanglandsData ar ε r) (W : Z.Weil k v (pl k v)) {V} (par : ArtinGalois.Aut.HasFiniteLocalParameter r (pl k v) φ V)
    {U : Fin n → LocalCorrespondence.WD _ 1} (s : LocalCorrespondence.WD.IsSum U 0 V) {γ : Fin n → GQ → ℂ_[B.p]}
    (hγ : ∀ j, Z.IsChar (v.D ⊓ k.fixingSubgroup) .univ (γ j) ∧ ∀ u, γ j (W.θ u) = Bz.ι ((U j).ρ u 0 0)) : π.IsSumAt Bz.ι v γ := by
  obtain ⟨V', iso, N, e⟩ := Z.Weil.exists_diagonal s
  obtain ⟨σ, loc, i⟩ := par
  have : ∀ u g, RegularReciprocity.St.IsWeilGroupImage W.i u g → g ∈ v.D ∧ (LocalCorrespondence.LF.nrm (0 : ℝ) u • V'.ρ u).map Bz.ι = Matrix.diagonal (γ · g) := fun u g h => by
    obtain rfl := W.eq_θ h
    exact ⟨(W.mem u).1, by simp [e, LocalCorrespondence.LF.nrm, (hγ _).2]⟩
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact ⟨fun j => (hγ j).1, V', W.i, .refl _, ⟨ar, ε, r, σ, L, loc.2, Z.Form.FC.iso_trans i iso⟩, W.isOver, N, this⟩

set_option maxHeartbeats 800000 in
theorem toral (hF : FamilyTheorems) (M : G.Model Bz) {w} (hw : w ∈ M.S.R) : M.X.Toral w := by
  obtain ⟨v, hv⟩ := Z.exists_ofSeq_mem_prime M.S.K w
  obtain ⟨i, hi⟩ := (M.fits.R v).1 (hv.elim fun a h => h.2 ▸ M.S.R_primeSet.stable a (M.S.K_le_kF h.1).1 w hw)
  have ov : ArtinGalois.Fam.OvR G.D i fun m => pl _ (v m) := hi.mono fun m h => ⟨_, h.1, rfl, h.2⟩
  obtain ⟨τ, mem, tau⟩ := Z.exists_tauSeq (fieldSeq M.fits.K) v
  have W : ∀ m, Z.Weil G.D.K (v m) (pl _ (v m)) := fun m => (Z.Weil.nonempty _ _).some
  choose u du eu using fun m => (W m).inertia _ (mem m)
  choose Φ hΦ using fun m => Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl G.D.K (v m)))
  obtain ⟨ar, ε, r, L⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨⟨_, _, -, -, -, -, blk⟩, dia⟩ := hF.f8_2a _ _ _ _ _ G.fam i _ ov Φ hΦ
  choose δ hδ using dia ar ε r L
  have eι : ∀ z, Bz.ι z = algebraMap (Qp B.p) _ (B.iC.symm z) := fun z => by rw [← B.iC.apply_symm_apply z, M.base.ι, B.iC.symm_apply_apply]; rfl
  let d (u du) (j : Fin B.p) : G.fam.TT := if j.1 < B.b + 1 then 1 else algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (δ u du)
  have small : ∀ {χ x}, G.fam.Cl χ x → ∀ u du j, ‖algebraMap _ ℂ_[B.p] (x (d u du j)) - 1‖ < 1 := fun {χ x} cl u du j => by
    rw [← (algebraMap (Qp B.p) ℂ_[B.p]).map_one, ← map_sub, norm_algebraMap']
    dsimp only [d]; split_ifs
    · simp
    obtain ⟨a, e⟩ : ∃ a, δ u du = Iwasawa.of c.O (1, a) := (hδ u du).elim fun _ ⟨_, h⟩ => ⟨_, h.2.2⟩
    rw [e, show x (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (Iwasawa.of c.O (1, a))) = _ from cl.2.2.2.1 (1, a), map_one, Units.val_one, one_mul]
    exact ArtinSoluble.D.BoundaryPointRing.norm_char_sub ⟨χ.δ, χ.cδ.of_coeHom_comp⟩ a
  rw [Z.Family.Toral, M.fake.rank]
  refine ⟨M.S.R_deep w hw, v, τ, fun j => G.fam.toW (d u du j), hv, .of_forall fun m => (mem m).1, tau, fun j un => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := M.X.nonempty
    obtain ⟨χ, x, Fs, ext, ap, -⟩ := M.fake.forms y hy
    obtain ⟨a, e⟩ := un.exists_right_inv
    have : ‖y (G.fam.toW (d u du j) - 1)‖ < 1 := by
      have := (Ultra.norm_const _).trans_lt (small ap.1 u du j)
      rw [map_sub, map_one] at this ⊢; rwa [ext.1]
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) this (Z.Family.norm_le hy a)).ne (by rw [← norm_mul, ← map_mul, e, map_one, norm_one])
  obtain ⟨χ, x, Fs, ext, ap, is⟩ := M.fake.forms y hy
  obtain ⟨ex, blk⟩ := blk χ x Fs ap ar ε r L
  obtain ⟨U, hU⟩ := Filter.skolem.1 ex
  obtain ⟨-, -, unr, lim⟩ := blk U hU
  replace lim : ∀ (u : ∀ m, (LocalCorrespondence.lf (pl G.D.K (v m))).W) du j,
      Tendsto (fun m => Bz.ι ((U m j).ρ (u m) 0 0)) NatHyperfilter (𝓝 (algebraMap _ _ (x (d u du j)))) := fun u du j => by
    simp only [eι, d]
    refine ((continuous_algebraMap (Qp B.p) ℂ_[B.p]).tendsto _).comp ?_
    split_ifs with h
    · exact tendsto_nhds_of_eventually_eq (unr.mono fun m k => by
        simpa [Matrix.mulVec, dotProduct] using congrFun ((Z.Form.FC.mem_inv (y := 1)).1 ((k j h).2.ge trivial) _ (du m)) 0)
    · exact lim i u _ ov du (hδ u du) j (not_lt.1 h)
  have near : ∀ j, ∀ᶠ m in NatHyperfilter, ∀ u : {u // LocalCorrespondence.LF.deg u = 0}, ‖Bz.ι ((U m j).ρ u.1 0 0) - 1‖ < 1 := fun j => by
    by_contra h
    have : ∀ m, Nonempty {u : (LocalCorrespondence.lf (pl G.D.K (v m))).W // LocalCorrespondence.LF.deg u = 0} := fun m => ⟨_, du m⟩
    obtain ⟨u, h⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 h).mono fun _ => not_forall.1)
    exact Ultrafilter.eventually_not.1 h (((lim _ (fun m => (u m).2) j).sub_const 1).norm.eventually_lt_const (small ap.1 _ _ j))
  choose! γ hγ ord using fun m j => (W m).exists_char_pro Bz.ι (U m j) (hΦ m) two_pos
  have sq : ∀ {m}, ArtinGalois.Fam.Blocks r (Φ m) (Fs m) (U m) → ∀ j, ‖Bz.ι ((U m j).ρ (Φ m) 0 0) ^ 2 - 1‖ < 1 := fun h j => by
    have := h.2 j
    rw [← norm_algebraMap' ℂ_[B.p], map_sub, ← eι] at this
    split_ifs at this
    · rw [map_one] at this; exact (Z.Weil.norm_pow_sub this 2).trans_lt this
    · rw [map_neg, map_one, ← norm_neg, neg_sub', neg_neg] at this; rw [← neg_sq]; exact (Z.Weil.norm_pow_sub this 2).trans_lt this
  refine ⟨γ, ?_, fun j => ?_⟩
  · filter_upwards [hU, is, eventually_all.2 near] with m h is near
    obtain ⟨V, par, s⟩ := h.1
    rw [(euler_sat hM is).1]
    exact ⟨isSumAt is L (W m) par s fun j => hγ m j (sq h j), (eventually_all.2 fun j => ord m j (sq h j) fun u du => near j ⟨u, du⟩).exists⟩
  · rw [ext.1]
    exact (Ultra.HasLim.const _).of_sub (tendsto_sub_nhds_zero_iff.2 ((lim u du j).congr' (hU.mono fun m h =>
      ((hγ m j (sq h j)).2 _).symm.trans (congrArg _ (eu m)))))

end Pol

theorem model_polarised (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements) (M : G.Model Bz) {g : 𝔾 B.p} (mem : g ∈ M.S.F) (not : g ∉ M.S.E.E) (sq : g * g ∈ M.S.K)
    (ε : eps B.p g = -1) : M.X.Polarised g where
  mu h hh := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
      M.S.eps_K h hh, map_one, sub_self]
  conj_mem _ := M.S.conj_mem_K mem
  sq := sq
  not_mem h := not ((M.fits.E g).2 (M.base.E.le h))
  eps_c := by simp [ε]
  forms c' h _ := Pol.forms hM hF M.base M.fake ((M.fits.F g).1 mem) (mt (M.fits.E g).2 not) (map_mul (toAbsoluteGalois B.p) g g ▸ (M.fits.K _).1 sq) <|
    (fieldSeq M.fits.K ((fun _ => (toAbsoluteGalois B.p g)⁻¹) * c')).1 <| (M.fits.K _).2 <| by
      convert (M.fits.K _).1 h using 1
      rw [map_mul]; change toAbsoluteGalois B.p (ofAbsGaloisRat B.p (toAbsoluteGalois B.p g)⁻¹ * _) = _; simp
  toral _ h n := Pol.toral hM hF M ((M.level.le h).resolve_left n)

end ArtinSoluble.Main.LayerFamilies
