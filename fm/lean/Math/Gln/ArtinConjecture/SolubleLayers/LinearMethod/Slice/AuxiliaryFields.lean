import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.FieldsChebotarev
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.GrunwaldWang
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.ChartsAndRanks
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

structure IsAux (Q : Finset D.Probe) (L M N : D.Layer) : Prop where
  safe : N.Safe
  le : N ≤ M
  leL : M ≤ L
  comm : ∀ g ∈ L.U, ∀ h ∈ D.Kω, g * h * g⁻¹ * h⁻¹ ∈ N.U
  sep : ∀ v ∈ R.Setting.primesUnderProbes Q, ∀ v' ∈ R.Setting.primesUnderProbes Q,
    (∀ g ∈ D.Kω, g • v ∈ v.prime N.U ↔ g • v' ∈ v'.prime N.U) → v' ∈ v.prime D.Kω
  index : N.U.toSubgroup.relIndex M.U = p
  nonSplit : ∀ v ∈ pPlaces p, ∀ g ∈ M.U, g • v ∈ v.prime N.U
  split : ∀ v ∈ R.Setting.primesUnderProbes Q, v.Split M.U N.U
  ell : ∃ n : ℕ, ∀ g ∈ M.U, g ∈ N.U ↔ ‖D.B.ell g‖ ≤ (p : ℝ)⁻¹ ^ n

namespace Fields

theorem conj_D {u : Place p} {x} (g : 𝔾 p) (h : x ∈ u.D) : g * x * g⁻¹ ∈ (g • u).D := Place.mem_D_smul.2 (by simpa [mul_assoc])

theorem exists_core (U : Subgroup (𝔾 p)) (o : IsOpen (U : Set (𝔾 p))) (n : ℕ) (pw : ∀ g ∈ D.Kω, g ^ p ^ n ∈ U)
    (un : ∀ w ∉ pPlaces p, ¬ D.Good w → w.I ⊓ D.Kω ≤ U) : ∃ Y : D.Layer, ∀ x, x ∈ Y.U ↔ x ∈ D.Kω ∧ ∀ g ∈ D.Kc, g * x * g⁻¹ ∈ U := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o U.one_mem
  obtain ⟨V, m⟩ : ∃ V : Subgroup (𝔾 p), ∀ x, x ∈ V ↔ x ∈ D.Kω ∧ ∀ g ∈ D.Kc, g * x * g⁻¹ ∈ U :=
    ⟨D.Kω ⊓ ⨅ g ∈ D.Kc, U.comap (MulAut.conj g).toMonoidHom, by simp⟩
  have o : IsOpen (V : Set (𝔾 p)) := Subgroup.isOpen_of_openSubgroup V (U := D.Kω ⊓ W.1) fun x h => (m x).2 ⟨h.1, fun g _ => hW (W.isNormal'.conj_mem x h.2 g)⟩
  have le : V ≤ D.Kω := fun x h => ((m x).1 h).1
  have cω {g x} (h : g ∈ D.Kc) (k : x ∈ D.Kω) := D.conj_mem_Kω (D.basicData_Kc_le_F h) k
  have c : ∀ g ∈ D.Kc, ∀ x ∈ V, g * x * g⁻¹ ∈ V := fun g h x k => (m _).2 ⟨cω h (le k), fun l hl => by simpa [mul_assoc] using ((m x).1 k).2 _ (mul_mem hl h)⟩
  have G : IsGalPExt p D.Kω.toSubgroup V := ⟨o, le, fun g h => c g (D.setting_le_conjugationFixedField (D.Kω_le_K h)), n, fun x k => (m _).2 ⟨pow_mem k _, fun g h => by simpa using pw _ (cω h k)⟩⟩
  refine ⟨⟨⟨V, o⟩, le, G.proPKer_le, c, fun w a b x h => ?_⟩, m⟩
  have k : x ∈ D.Kω := (⊤ : D.Layer).unram w a b h
  exact (m x).2 ⟨k, fun g hg => un (g • w) (mt Place.smul_mem_pPlaces.1 a) (mt (D.good_smul (D.basicData_Kc_le_F hg)).1 b) ⟨Place.mem_I_smul.2 (by simpa [mul_assoc] using h.1), cω hg k⟩⟩

theorem exists_char {T : Set (Place p)} (hT : IsLevel D.Kω T) {v} (hv : v ∈ T) : ∃ U : Subgroup (𝔾 p), IsOpen (U : Set (𝔾 p)) ∧ (∀ g ∈ D.Kω, g ^ p ^ 1 ∈ U) ∧
    (∀ g ∈ D.Kω, ∀ h ∈ D.Kω, g * h * g⁻¹ * h⁻¹ ∈ U) ∧ (∀ w, ¬ D.Good w → w.I ⊓ D.Kω ≤ U) ∧ ∀ w ∈ T, w.D ⊓ D.Kω ≤ U ↔ w ∉ v.prime D.Kω := by
  obtain ⟨Q, aux, -, onto⟩ := ArtinSoluble.Aux.exists_onto (𝒜 := {g | D.IsNontrivialInGamma g}) D.p_ne_two (D.K_complex.mono D.Kω_le_K) hT (.of_dense fun g h => mem_closure_iff.2 fun s o m => by
    obtain ⟨U, hU⟩ := ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_open_mul o m
    obtain ⟨x, a, b, c, d⟩ := D.exists_goodElt (D.Kω_le_K h.1) U.1
    exact ⟨_, hU x a, d, Subgroup.mul_mem _ h ⟨D.K1_le_Kω b, c⟩⟩)
  have good (w) (m : w ∈ Q) : D.Good w := by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob D.Kω
    obtain ⟨a, ⟨_, ne⟩, k, e⟩ := aux.cl_frob m hφ
    have eq {g} (h : g ∈ D.Kω) : D.classGroupToMinusQuotient (pPlaces p) (Cl.map D.Kω_le_K le_rfl (cl D.Kω (pPlaces p) g)) = D.toΓ ⟨g, D.Kω_le_K h⟩ := by
      rw [cl, dif_pos (by exact h)]; exact congr_arg D.toΓ (Subtype.ext (show 1 * g * 1⁻¹ = g by simp))
    exact ⟨(aux.isMoving m).not_mem_pPlaces, φ, hφ.mem_D, D.Kω_le_K hφ.mem, by rwa [← eq hφ.mem, e _ hT.2, eq k]⟩
  obtain ⟨φ, hφ⟩ := v.exists_isFrob D.Kω
  obtain ⟨E, hE⟩ := onto.frob_basis (fun _ : Unit => v) _ (fun _ => hφ) (fun _ => hv) (fun _ _ _ _ _ => rfl) subset_rfl
  obtain ⟨F, h1, h2, h3⟩ := onto.exists_char (fun _ : Unit => v) (fun _ => hv) (fun _ _ _ _ _ => rfl) fun _ =>
    ((ArtinSoluble.Aux.mulHom (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) ()) (continuous_apply ())).comp E).comp ((toCl _ Q).comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩)
  replace h1 (x : D.Kω.toSubgroup) (m : x.1 ∈ v.D) : F x = .ofAdd ((E (cl D.Kω Q x)).toAdd ()) := by rw [cl, dif_pos x.2]; exact h1 () x m
  obtain ⟨U, o, m⟩ : ∃ U : Subgroup (𝔾 p), IsOpen (U : Set (𝔾 p)) ∧ ∀ x : D.Kω.toSubgroup, x.1 ∈ U ↔ ArtinSoluble.Aux.red p 1 (F x) = 1 :=
    ⟨((ArtinSoluble.Aux.red p 1).comp F).toMonoidHom.ker.map (Subgroup.subtype _), D.Kω.isOpen.isOpenMap_subtype_val _
      ((isOpen_discrete {1}).preimage ((ArtinSoluble.Aux.red p 1).comp F).continuous), fun _ => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)⟩
  have one (x) (e : F x = 1) : x.1 ∈ U := by rw [m, e, map_one]
  refine ⟨U, o, fun g h => (m (⟨g, h⟩ ^ p ^ 1)).2 ?_, fun g a h b => (m (⟨g, a⟩ * ⟨h, b⟩ * ⟨g, a⟩⁻¹ * ⟨h, b⟩⁻¹)).2 (by simp only [map_mul, map_inv]; simp),
    fun w n x k => one ⟨x, k.2⟩ ?_, fun w t => ⟨?_, fun n x k => one _ (h2 w t (fun _ => n) ⟨x, k.2⟩ k.1)⟩⟩
  · rw [map_pow, map_pow, ← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · by_cases c : w ∈ v.prime D.Kω
    · exact ArtinSoluble.Aux.unram_of_mem_prime F c (fun x i => by rw [h1 x (v.I_le_D i), cl_eq_one_of_mem_I (aux.disjoint.notMem_of_mem_left hv) i, map_one]; rfl) _ k.1
    exact h3 w (mt (good w) n) (fun _ => c) _ k.1
  rintro le ⟨g, hg, rfl⟩
  have z := (m (⟨g, hg⟩ * ⟨φ, hφ.mem⟩ * ⟨g, hg⟩⁻¹)).1 (le ⟨conj_D g hφ.mem_D, Subtype.prop _⟩)
  rw [map_mul F, map_mul F, map_inv, mul_inv_cancel_comm, h1 _ hφ.mem_D, hE (), toAdd_ofAdd, Pi.single_eq_same] at z
  have : Fact (1 < p ^ 1) := ⟨Nat.one_lt_pow one_ne_zero (Fact.out : p.Prime).one_lt⟩
  exact one_ne_zero ((PadicInt.toZModPow (p := p) 1).map_one.symm.trans z)

variable (Q) in
theorem exists_sep {L : D.Layer} (sf : L.Safe) : ∃ A : D.Layer, (L ⊓ A).Safe ∧ (∀ g ∈ D.Kω, ∀ h ∈ D.Kω, g * h * g⁻¹ * h⁻¹ ∈ A.U) ∧
    ∀ v ∈ R.Setting.primesUnderProbes Q, ∀ v' ∈ R.Setting.primesUnderProbes Q, (∀ g ∈ v'.D ⊓ D.Kω, g • v ∈ v.prime A.U) → v' ∈ v.prime D.Kω := by
  obtain ⟨u, hu⟩ : (pPlaces p).Nonempty := ⟨_, D.B.place_mem 1⟩
  obtain ⟨W, hW⟩ : ∃ W : LimitField p, ∀ x ∈ W, x ∈ L.U ⊓ D.K1 ∧ ∃ i : u.I, i.1 ∈ L.U ⊓ D.K1 ∧ eps p i = eps p x := by
    let E := ((L.U ⊓ D.K1).toSubgroup.subgroupOf u.I).map ((eps p).toMonoidHom.comp u.I.subtype)
    have : CompactSpace u.I := isCompact_iff_compactSpace.1 u.isClosed_I.isCompact
    have : (L.U ⊓ D.K1).toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : E.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd _ fun a =>
      let ⟨g, m, e⟩ := exists_mem_I_eps_eq hu a; ⟨⟨g, m⟩, e⟩)⟩
    exact ⟨L.U ⊓ D.K1 ⊓ ⟨E.comap (eps p).toMonoidHom, (E.isOpen_of_isClosed_of_finiteIndex (((L.U ⊓ D.K1).isClosed.preimage (X := u.I) continuous_subtype_val).isCompact.image
      ((eps p).continuous.comp continuous_subtype_val)).isClosed).preimage (eps p).continuous⟩, fun _ h => h⟩
  have this (c : 𝔾 p ⧸ W.toSubgroup) : ∃ w : Place p, ∀ l ∈ D.K, ↑l = c → D.Good w ∧ ∃ x ∈ w.D, c = x := by
    by_cases h : ∃ l ∈ D.K, ↑l = c
    swap
    · exact ⟨u, fun l a b => (h ⟨l, a, b⟩).elim⟩
    obtain ⟨l, k, rfl⟩ := h
    obtain ⟨v, ov, _, gd, _, _, _, _⟩ := D.plenty_good.exists_prime le_rfl (isLevel_pPlaces _).1 k W
    exact ⟨v.w, fun _ _ _ => ⟨gd, v.φ, ov.isFrob.mem_D, QuotientGroup.eq.2 (by assumption)⟩⟩
  choose z hz using this
  have ps := D.isPrimeSet_primesUnderProbes Q
  obtain ⟨T, hT, sT, -⟩ := G.Fld.exists_level (G.PlaceDescent.bdd_union ps.finite (G.PlaceDescent.bdd_range z))
  have ωc := D.Kω_le_K.trans D.setting_le_conjugationFixedField
  obtain ⟨n, v, re⟩ := IsPrimeSet.exists_reps (K := D.Kω) (ps.mono ωc)
  choose U o pw cm un sp using fun i => exists_char (D := D) (hT.mono le_top) (sT (.inl (re.1 i)))
  obtain ⟨A, mA⟩ := exists_core (D := D) (⨅ i, U i) (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite o) 1 (fun g h => Subgroup.mem_iInf.2 fun i => pw i g h)
    fun w _ h => le_iInf fun i => un i w h
  simp only [Subgroup.mem_iInf] at mA
  have cω {g x} (h : g ∈ D.Kc) (k : x ∈ D.Kω) := D.conj_mem_Kω (D.basicData_Kc_le_F h) k
  have split {w x} (t : w ∈ T) (h : w ∈ pPlaces p ∨ D.Good w) (d : x ∈ w.D) (k : x ∈ D.Kω) : x ∈ A.U :=
    (mA x).2 ⟨k, fun g hg i => (sp i _ (hT.stable g trivial _ t)).2 (fun ⟨l, hl, e⟩ => by
      obtain ⟨q, -, l, hl, rfl⟩ : w ∈ R.Setting.primesUnderProbes Q := by simpa [e] using ps.1 _ (inv_mem hg) _ (ps.1 l (ωc hl) _ (re.1 i))
      exact h.elim (mt Place.smul_mem_pPlaces.1 q.notMem_pPlaces) (mt (D.good_smul (D.K_le_F hl)).1 q.not_good)) ⟨conj_D g d, cω hg k⟩⟩
  refine ⟨A, fun g hg => ?_, fun g a h b => (mA _).2 ⟨mul_mem (cω (ωc a) b) (inv_mem b), fun l k i => by simpa [mul_assoc] using cm i _ (cω k a) _ (cω k b)⟩, fun w a w' b H => ?_⟩
  · obtain ⟨l, hl, r, e⟩ := sf g hg
    obtain ⟨gd, x, d, k⟩ := hz _ l (L.le_K hl) rfl
    obtain ⟨x, rfl⟩ := mul_left_surjective l x
    obtain ⟨m, i, mi, ei⟩ := hW x (by simpa using QuotientGroup.eq.1 k)
    have lx : l * x ∈ L.U := mul_mem hl m.1
    have k1 : x * i.1⁻¹ ∈ D.K1 := (mul_mem m (inv_mem mi)).2
    exact ⟨l * x * i.1⁻¹, mul_mem ⟨lx, split (sT (.inr ⟨_, rfl⟩)) (.inr gd) d (L.le_Kω lx)⟩ (inv_mem ⟨mi.1, split (hT.2 hu) (.inl hu) (u.I_le_D i.2) (L.le_Kω mi.1)⟩),
      by rw [mul_assoc, D.rot_mul_Kω (L.le_Kω hl) (D.K_le_F (D.K1_le_K k1)), (D.mem_K1.1 k1).2, add_zero, r], by simp [ei, e]⟩
  obtain ⟨i, g, hg, e⟩ := re.2 w' b
  by_contra n
  refine (sp i w' (sT (.inl b))).1 (fun x m => ?_) ⟨g, hg, e⟩
  obtain ⟨y, hy, k⟩ := H x m
  obtain ⟨y1, y2⟩ := (mA _).1 (A.U.inv_mem hy)
  exact ((U i).mul_mem_cancel_left (x := y⁻¹) (by simpa using y2 1 (one_mem _) i)).1 ((sp i w (sT (.inl a))).2
    (fun ⟨l, hl, e'⟩ => n ⟨g * l⁻¹, mul_mem hg (inv_mem hl), by simp [mul_smul, ← e', e]⟩) ⟨Place.mem_D.2 (by rw [mul_smul, ← k, inv_smul_smul]), D.Kω.mul_mem y1 m.2⟩)

theorem ell_mul {x y} (a : x ∈ D.K) (b : y ∈ D.K) : D.B.ell (x * y) = D.B.ell x + D.B.ell y := D.B.ell_mul (D.E_eq ▸ D.K_le_E a) (D.E_eq ▸ D.K_le_E b)

variable (D) in
def ellK : D.GK →* Multiplicative ℚ_[p] := .mk' (fun g => .ofAdd (D.B.ell g)) fun a b => ell_mul a.2 b.2

theorem ell_inv {x} (a : x ∈ D.K) : D.B.ell x⁻¹ = -D.B.ell x := (ellK D).map_inv ⟨x, a⟩

theorem norm_conj (g x : 𝔾 p) : ‖D.B.ell (g * x * g⁻¹)‖ = ‖D.B.ell x‖ := by rw [D.B.ell_conj, norm_units_zsmul]

variable (D) in
theorem exists_pow {r : ℝ} (h : 0 < r) : ∃ n : ℕ, ∀ g ∈ D.K, ‖D.B.ell (g ^ p ^ n)‖ ≤ r := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn D.B.continuous_ell.continuousOn
  obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).mul_const c).eventually_le_const (u := r) (by simpa)).exists
  refine ⟨n, fun g k => le_trans ?_ l⟩
  rw [show D.B.ell (g ^ p ^ n) = p ^ n • D.B.ell g from (ellK D).map_pow ⟨g, k⟩ _, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
  gcongr; exact hc g trivial

variable (D) in
theorem exists_ell {r : ℝ} (h : 0 < r) : ∃ Y : D.Layer, Y.IsAnticyclotomic₂ ∧ ∀ x ∈ D.Kω, x ∈ Y.U ↔ ‖D.B.ell x‖ ≤ r := by
  obtain ⟨n, hn⟩ := exists_pow D h
  have z {x} (e : D.B.ell x = 0) : ‖D.B.ell x‖ ≤ r := by simp [e, h.le]
  obtain ⟨Y, m⟩ := exists_core (D := D) (.ofDiv {x | x ∈ D.K ∧ ‖D.B.ell x‖ ≤ r} ⟨1, one_mem _, z (ellK D).map_one⟩ fun x a y b => ⟨mul_mem a.1 (inv_mem b.1), by
      rw [ell_mul a.1 (inv_mem b.1), ell_inv b.1]; exact (Padic.nonarchimedean _ _).trans (by simp [a.2, b.2])⟩)
    (D.K.isOpen.inter (t := {x | ‖D.B.ell x‖ ≤ r}) (by simpa [Set.preimage] using (IsUltrametricDist.isOpen_closedBall 0 h.ne').preimage D.B.continuous_ell)) n
    (fun g k => ⟨pow_mem (D.Kω_le_K k) _, hn g (D.Kω_le_K k)⟩) fun w a _ x k => ⟨D.Kω_le_K k.2, z (D.B.ell_unr a k.1)⟩
  replace m (x) (k : x ∈ D.Kω) : x ∈ Y.U ↔ ‖D.B.ell x‖ ≤ r := (m x).trans ⟨fun h => (norm_conj 1 x).ge.trans (h.2 1 (one_mem _)).2,
    fun h => ⟨k, fun g c => ⟨D.Kω_le_K (D.conj_mem_Kω (D.basicData_Kc_le_F c) k), (norm_conj g x).trans_le h⟩⟩⟩
  have top := R.Setting.Layer.isAnticyclotomic_top (D := D.toR)
  refine ⟨Y, ⟨fun g a x b => (m _ (top.abelian g a x b)).2 (z ?_), fun g a => (m _ (top.inverts g a)).2 (z ?_)⟩, m⟩
  · rw [ell_mul (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b), ell_mul (mul_mem a b) (inv_mem a), ell_mul a b, ell_inv a, ell_inv b]; ring
  rw [ell_mul (D.Kω_le_K (D.conj_mem_Kω D.c_mem_F a)) (D.Kω_le_K a), D.B.ell_conj, ArtinSoluble.L.Base.sign, if_neg (D.E_eq ▸ D.c_notMem_E)]; simp

end Fields

open Fields in
theorem exists_aux {L : D.Layer} (sf : L.Safe) (s : L.Splits Q) : ∃ M N, IsAux Q L M N := by
  obtain ⟨A, safe, comm, sep⟩ := Fields.exists_sep Q sf
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (L ⊓ A).U.isOpen (L ⊓ A).U.one_mem
  have pos (n : ℕ) : 0 < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))) n
  obtain ⟨x, d, xW, n, e⟩ : ∃ x ∈ (D.B.place 1).D, x ∈ W.1 ∧ ∃ n : ℕ, ‖D.B.ell x‖ = (p : ℝ)⁻¹ ^ n := by
    obtain ⟨x, i, m, ne⟩ := D.B.exists_ell_ne W.1 (D.B.place_mem 1)
    obtain ⟨k, hk⟩ := Fields.exists_pow D one_pos
    have K := (L ⊓ A).le_K (hW m)
    exact ⟨x ^ p ^ k, pow_mem (Place.I_le_D _ i) _, pow_mem m _, _, (PadicInt.norm_eq_zpow_neg_valuation (x := ⟨_, hk x K⟩) fun z =>
      smul_ne_zero (NeZero.ne (p ^ k)) ne (((ellK D).map_pow ⟨x, K⟩ (p ^ k)).symm.trans (congrArg Subtype.val z))).trans (by rw [zpow_neg, zpow_natCast, inv_pow])⟩
  choose Y an mY using fun n => Fields.exists_ell D (pos n)
  have mem (n) {g} (m : g ∈ (L ⊓ A).U) : g ∈ (L ⊓ A ⊓ Y n).U ↔ ‖D.B.ell g‖ ≤ (p : ℝ)⁻¹ ^ n := (and_iff_right m).trans (mY n g ((L ⊓ A).le_Kω m))
  obtain ⟨f, hf⟩ : ∃ f : (L ⊓ A ⊓ Y n).U.toSubgroup →* Multiplicative (ZMod p), ∀ g, f g = 1 ↔ g.1 ∈ (L ⊓ A ⊓ Y (n + 1)).U := by
    choose a ha using fun g : (L ⊓ A ⊓ Y n).U.toSubgroup => show ∃ a : ℤ_[p], a = D.B.ell g / D.B.ell x from
      ⟨⟨_, by rw [norm_div, e, div_le_one (pos n), ← mem n g.2.1]; exact g.2⟩, rfl⟩
    refine ⟨.mk' (fun g => .ofAdd (a g).toZMod) fun g h => (congrArg PadicInt.toZMod (PadicInt.ext ?_)).trans (map_add _ (a g) (a h)), fun g => ?_⟩
    · rw [PadicInt.coe_add, ha, ha, ha, ← add_div, ← Fields.ell_mul (L.le_K g.2.1.1) (L.le_K h.2.1.1)]; rfl
    change a g ∈ RingHom.ker PadicInt.toZMod ↔ _
    rw [mem _ g.2.1, pow_succ', ← div_le_iff₀ (pos n), ← e, ← norm_div, ← ha, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simpa using (PadicInt.norm_le_pow_iff_mem_span_pow (a g) 1).symm
  have su (v) (hv : v ∈ pPlaces p) (z) : ∃ g, f g = z ∧ g.1 ∈ v.D := by
    obtain ⟨g, rfl⟩ : ∃ g : 𝔾 p, g • D.B.place 1 = v := Place.char_eq_iff.1 (Eq.trans (D.B.place_mem 1) (Eq.symm hv))
    have m := hW (W.isNormal'.conj_mem x xW g)
    have e := (Fields.norm_conj g x).trans e
    obtain ⟨k, hk⟩ := mem_powers_of_prime_card (G := Multiplicative (ZMod p)) (p := p) (g := f ⟨_, (mem n m).2 e.le⟩) (g' := z) (Nat.card_zmod p) fun z => ((mem (n + 1) m).1 ((hf _).1 z)).not_gt
      (e.ge.trans_lt' <| mul_lt_of_lt_one_right (pos n) (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
    exact ⟨_, (map_pow f _ k).trans hk, Subgroup.pow_mem _ (conj_D g d) k⟩
  refine ⟨L ⊓ A ⊓ Y n, L ⊓ A ⊓ Y (n + 1), R.Layers.safe_inf safe (an _), fun g m => (mem n m.1).2 (((mem _ m.1).1 m).trans (mul_le_of_le_one_right (pos n).le p.cast_inv_le_one)),
    inf_le_left.trans inf_le_left, fun g a h b => ⟨⟨?_, comm g (L.le_Kω a) h b⟩, (an _).abelian g (L.le_K a) h (D.Kω_le_K b)⟩,
    fun v a v' b H => sep v a v' b fun g m => ((H g m.2).2 ⟨1, one_mem _, (one_smul _ _).trans (Place.mem_D.1 m.1).symm⟩).imp fun _ k => ⟨k.1.1.2, k.2⟩,
    ?_, fun v hv g m => ?_, ?_, n + 1, fun g m => mem _ m.1⟩
  · simpa [mul_assoc] using mul_mem a (L.conj_mem h (D.setting_le_conjugationFixedField (D.Kω_le_K b)) _ (inv_mem a))
  · rw [Subgroup.relIndex, ← show f.ker = (L ⊓ A ⊓ Y (n + 1)).U.toSubgroup.subgroupOf _ from Subgroup.ext hf]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f fun z => (su _ (D.B.place_mem 1) z).imp fun _ => And.left).toEquiv).trans (Nat.card_zmod p)
  · obtain ⟨y, e, d⟩ := su v hv (f ⟨g, m⟩)⁻¹
    exact ⟨g * y, (hf (⟨g, m⟩ * y)).1 (by rw [map_mul, e, mul_inv_cancel]), by rw [mul_smul, Place.mem_D.1 d]⟩
  rintro _ ⟨q, -, g, hg, rfl⟩ y m
  exact ⟨m.2.1, by simpa [mul_assoc] using ((Y _).conj_mem g (D.setting_le_conjugationFixedField hg) _
    (q.split_of_isAnticyclotomic (an (n + 1)) ⟨Place.mem_D_smul.1 m.1, D.K.mul_mem (mul_mem (inv_mem hg) (L.le_K m.2.1.1)) hg⟩))⟩

end ArtinSoluble.L.SliceTheory
