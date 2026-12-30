import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.OpenPuncturedDiscs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.LogarithmPrimitiveDlog
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.Continuity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.HoledDiscs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.FibreFunctions
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
open Polynomial Top
variable {r ρ : ℝ} {t : AddChar (PInvertedNaturals p) S} {φ ψ : AlexanderSpanierDeRhamCochain p R}
namespace Top

theorem discWithHoles_disc : discWithHoles Z r Empty.elim (fun _ => r) = Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X ≤ r} := by ext; simp [discWithHoles]
theorem discWithHoles_circle : discWithHoles Z r (fun _ : Unit => 0) (fun _ => r) = Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X = r} := by ext; simp [discWithHoles, le_antisymm_iff]

theorem proper_disc : IsProper CAlgHom (Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X ≤ r}) Z := by
  refine ⟨fun _ m => m.1, fun V le c => ?_⟩
  rw [above, inter_right_comm, ← preimage_inter, inter_eq_right.2 le]
  have this (P : R[X]) : ∃ B, ∀ y ∈ Pt.comap CAlgHom ⁻¹' V ∩ {y | y X ≤ r}, y P ≤ B := by
    induction P using Polynomial.induction_on' with
    | add P Q a b => obtain ⟨A, a⟩ := a; obtain ⟨B, b⟩ := b; exact ⟨A ⊔ B, fun y m => (y.add_le _ _).trans (max_le_max (a y m) (b y m))⟩
    | monomial n a =>
      obtain ⟨B, b⟩ := c.bddAbove_image (Pt.continuous_val a).continuousOn
      refine ⟨B * r ^ n, fun y m => ?_⟩
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have := b ⟨_, m.1, rfl⟩
      exact mul_le_mul this (pow_le_pow_left₀ (y.nonneg _) m.2 n) (by positivity) ((y.nonneg _).trans this)
  choose B hB using this
  exact (Pt.isCompact_le B).of_isClosed_subset ((c.isClosed.preimage (Pt.continuous_comap _)).inter (isClosed_le (Pt.continuous_val _) continuous_const)) fun y m P => hB P y m
end Top

theorem isLine_affine (h : IsSpace Z) : IsLine CAlgHom X (Pt.comap CAlgHom ⁻¹' Z) Z (Ioi 0) := by
  have H (r) (pos : 0 < r) : IsDiscWithHoles Z r (fun _ : Unit => 0) fun _ => r := ⟨h, pos, by simpa, by simp [pos.le], by simp⟩
  refine ⟨h, fun _ => id, fun _ _ _ => And.left, fun y _ => ⟨_, (y.nonneg X).trans_lt (lt_add_one _), lt_add_one _⟩, fun _ _ => proper_disc,
    fun r pos k ω => ?_, fun r pos k ω => ?_, fun r pos k φ ψ a b e => ?_⟩
  · rw [← discWithHoles_disc]; intro c
    obtain ⟨φ, ψ, e, a, -⟩ := IsDiscWithHoles.surj ⟨h, pos, by simp, by simp, by simp⟩ c
    exact ⟨φ, a, by simpa [holeSum] using e⟩
  · rw [← discWithHoles_circle]; intro c
    obtain ⟨φ, ψ, e, a, b⟩ := (H r pos).surj c
    exact ⟨φ, _, a, b (), by simpa [holeSum] using e⟩
  · simpa using (H r pos).inj a (fun _ => b) (by simpa [holeSum, discWithHoles_circle])

theorem IsLine.shrink {t I} (h : IsLine f t Z' Z I) (ρ : ℝ) : IsLine f t (Z' ∩ {y | y t < ρ}) Z (I ∩ Iio ρ) := by
  have a {r} (l : r < ρ) : Z' ∩ {y | y t < ρ} ∩ {y | y t ≤ r} = Z' ∩ {y | y t ≤ r} := by grind
  have b {r} (l : r < ρ) : Z' ∩ {y | y t < ρ} ∩ {y | y t = r} = Z' ∩ {y | y t = r} := by grind
  refine ⟨h.1, fun r m => h.pos r m.1, fun r m s l => ⟨h.lower r m.1 l, l.2.trans m.2⟩, fun y m => ?_, fun r m => a m.2 ▸ h.proper r m.1,
    fun r m => a m.2 ▸ h.disc r m.1, fun r m => b m.2 ▸ h.surj r m.1, fun r m => b m.2 ▸ h.inj r m.1⟩
  obtain ⟨r, i, l⟩ := h.lt y m.1; obtain ⟨s, u, v⟩ := exists_between (lt_min l m.2)
  exact ⟨s, (lt_min_iff.1 v).imp_left fun v => h.lower r i ⟨(y.nonneg _).trans_lt u, v⟩, u⟩

theorem isLine_disc (h : IsSpace Z) (ρ : ℝ) : IsLine CAlgHom X {y | y.comap CAlgHom ∈ Z ∧ y X < ρ} Z (Ioo 0 ρ) := (isLine_affine h).shrink ρ

namespace Top
theorem line_dense {Ω Ω' : Geo p} (i : Ω →+* Ω') (hi : ∀ a, ‖i a‖ = ‖a‖) (w : Ω') :
    ∃ F : Filter Ω, F.NeBot ∧ ∀ P : Polynomial Ω, Tendsto (‖P.eval ·‖) F (𝓝 ‖P.eval₂ i w‖) := by
  refine ⟨comap (fun z b => ‖z + b‖) (𝓝 fun b => ‖w + i b‖), comap_neBot fun U m => ?_, fun P => ?_⟩
  · rw [nhds_pi, Filter.mem_pi] at m; obtain ⟨s, fin, N, hN, le⟩ := m
    obtain ⟨a, -, min⟩ := exists_min_image _ (‖w + i ·‖) (fin.insert 0) (insert_nonempty _ _)
    have this (b) (m : b ∈ s) : ∀ᶠ r in 𝓝[>] ‖w + i a‖, r ≠ ‖b - a‖ ∧ r ⊔ ‖b - a‖ ∈ N b := by
      refine .and ((eventually_cofinite_ne _).filter_mono ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)))
        (nhdsWithin_le_nhds (Continuous.tendsto' (f := (· ⊔ ‖b - a‖)) (by fun_prop) _ _ ?_ (hN b)))
      have l : ‖w + i a‖ ≤ ‖w + i b‖ := min b (.inr m)
      rw [← hi, map_sub]
      exact (max_le l (by simpa only [add_sub_add_left_eq_sub, sub_zero, zero_sub, norm_neg, max_eq_left l] using LF.norm_sub_le_max (w + i b) 0 (w + i a))).antisymm
        (by simpa using IsUltrametricDist.norm_add_le_max (w + i a) (i b - i a))
    obtain ⟨r, l, H⟩ := (nhdsGT_basis _).eventually_iff.1 (fin.eventually_all.2 this)
    obtain ⟨c, hc⟩ := PerfectoidKunneth.exists_norm (p := p) (norm_nonneg _) l; rw [← norm_algebraMap' Ω c] at hc
    refine ⟨algebraMap _ _ c - a, le fun b m => ?_⟩
    beta_reduce; rw [sub_add_eq_add_sub, add_sub_assoc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (H hc b m).1]; exact (H hc b m).2
  refine Submonoid.closure_induction ?_ (by simp [tendsto_const_nhds]) (fun _ _ _ _ a b => by simpa using a.mul b) (IsAlgClosed.splits P)
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩); · simp [hi, tendsto_const_nhds]
  simpa using (tendsto_comap (f := fun z b : Ω => ‖z + b‖) (x := 𝓝 fun b => ‖w + i b‖)).apply_nhds a

theorem level_X (n) : level f t n X = t (PerfectoidKunneth.rt p n) := (aevalTower_X _ _).trans (congrArg t (Subtype.ext (by simp [ppow, PerfectoidKunneth.rt])))
theorem level_C (n) : (level f t n).comp CAlgHom = f := AlgHom.ext (aevalTower_C _ _)
theorem level_pow (n) : level f t n (X ^ p ^ n) = t 1 := by rw [map_pow, level_X, PerfectoidKunneth.addChar_root_pow]
end Top

namespace IsPerfDisc
theorem exists_lim {W} (h : IsPerfDisc f t Z' Z) (le : W ⊆ Z') (hW : IsProper f W Z) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ_[p] T) (g : R →ₐ[ℂ_[p]] T)
    (E : _) (d : ℕ → T →ₐ[ℂ_[p]] R[X]) (x : T), IsLim f Z W g E (fun n => (level f t n).comp (d n)) ∧ IsIso E W (Pt.comap E '' W) ∧ E x = t 1 ∧
    ∀ n, d n x = X ^ p ^ n ∧ (d n).comp g = CAlgHom := by
  have e : (MvPolynomial.aevalTower f t).comp (IsScalarTower.toAlgHom _ _ _) = f := by ext; simp
  refine ⟨MvPolynomial (PInvertedNaturals p) R, _, _, _, _, fun n => MvPolynomial.aevalTower CAlgHom fun a => X ^ ⌊a.1 * p ^ n⌋₊, .X 1,
    ⟨h.base, hW, e, fun n => by ext; simp [level], fun P => ?_⟩, isIso_image hW e fun y u z v a ε pos => ?_, by simp, fun n => ⟨?_, by ext1; simp⟩⟩
  · induction P using MvPolynomial.induction_on with
    | C a => simp [level]
    | add P Q a b => filter_upwards [a, b] with n a b; rw [map_add, map_add, a, b]
    | mul_X P a b =>
      obtain ⟨j, m, q⟩ := a.2
      filter_upwards [b, eventually_ge_atTop j] with n b l
      have : a.1 * p ^ n = (m * p ^ (n - j) : ℕ) := by push_cast; rw [← q, mul_assoc, pow_mul_pow_sub _ l]
      rw [map_mul, map_mul, b, AlgHom.comp_apply, MvPolynomial.aevalTower_X, MvPolynomial.aevalTower_X, map_pow, level_X, ← t.map_nsmul_eq_pow, this, Nat.floor_natCast]
      generalize m * p ^ (n - j) = N at this
      exact congrArg (_ * t ·) (Subtype.ext (show (N : ℚ) * _ = _ by simp [← this, PerfectoidKunneth.rt, NeZero.ne p]))
  · exact exists_range_iff.1 (h.dense (MvPolynomial.aevalTower f t).range (fun a => ⟨.C a, by simp⟩) (fun a => ⟨.X a, by simp⟩) y (le u) z (le v) a ε pos)
  · rw [MvPolynomial.aevalTower_X, OneMemClass.coe_one, one_mul, ← Nat.cast_pow, Nat.floor_natCast]

theorem exists_level {W ω} (h : IsPerfDisc f t Z' Z) (le : W ⊆ Z') (hW : IsProper f W Z) (c : deRhamComplex.Closed W k ω) :
    ∀ᶠ n in atTop, ∃ ψ, deRhamComplex.Closed (Pt.comap (level f t n) '' W) k ψ ∧ deRhamComplex.Exact W k (ω - AlexanderSpanierDeRhamCochain.map (level f t n) ψ) := by
  obtain ⟨T, _, _, g, E, d, x, L, iso, -, hd⟩ := h.exists_lim le hW
  obtain ⟨φ, a, e⟩ := (iso.deRham_bijective_of_isIso (proper_space (proper_image hW L.lim) h.base) k).surj ω c
  filter_upwards [L.closed a] with n ⟨ψ, b, q⟩
  have := proper_onto (proper_image hW (level_C (t := t) n)) (hd n).2; rw [image_image] at this
  exact ⟨_, b.map this, by simpa [AlexanderSpanierDeRhamCochain.map_map] using e.add q⟩

theorem image_level (h : IsPerfDisc f t Z' Z) (n) : Pt.comap (level f t n) '' Z' = {y | y.comap CAlgHom ∈ Z ∧ y X < 1} := by
  refine Subset.antisymm (image_subset_iff.2 fun y m => ⟨?_, ?_⟩) fun y m => ?_
  · rw [Pt.comap_comap, level_C]; exact h.image.le ⟨y, m, rfl⟩
  · rw [← pow_lt_one_iff_of_nonneg (Pt.nonneg _ _) (NeZero.ne (p ^ n)), ← map_pow, Pt.comap_apply, level_pow]; exact h.lt y m
  obtain ⟨z, hz, e⟩ := h.image.ge m.1; obtain ⟨Ω, ψ, rfl, full⟩ := h.full z hz
  obtain ⟨Ω', i, φ, hi, rfl, q⟩ := Pt.exists_lift (ψ.comp f) y e.symm
  obtain ⟨F, _, T⟩ := line_dense i.toRingHom hi (φ X); obtain ⟨ρ, l, l1⟩ := exists_between m.2
  have pos := (Pt.nonneg _ _).trans_lt l
  have lt := pow_lt_one₀ pos.le l1 (NeZero.ne (p ^ n))
  refine image_mono ?_ (((h.compact _ (singleton_subset_iff.2 m.1) isCompact_singleton _ ⟨pow_pos pos _, lt⟩).image (Pt.continuous_comap _)).isClosed.mem_of_tendsto
    (b := F) (f := fun z => .of (aevalTower (ψ.comp f) z)) (Pt.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun P => ?_)) ?_)
  · exact fun _ m => m.1.1
  · have := T (P.map (ψ.comp f).toRingHom); simp only [eval_map, eval₂_map] at this
    rw [show φ = aevalTower (i.comp (ψ.comp f)) (φ X) from algHom_ext' (q.trans (by ext; simp)) (by simp)]; exact this
  filter_upwards [(T X).eventually_le_const (u := ρ) (by simpa using l)] with z le
  obtain ⟨τ, hτ⟩ := PerfectoidKunneth.exists_char (p := p) n z
  have le : ‖τ 1‖ ≤ ρ ^ p ^ n := by rw [← PerfectoidKunneth.addChar_root_pow τ n, hτ, norm_pow]; gcongr; simpa using le
  obtain ⟨χ, a, b, c⟩ := full τ (le.trans_lt lt)
  exact ⟨_, ⟨⟨a, (congrArg Pt.of b).trans e⟩, by simpa [c]⟩, congrArg Pt.of (algHom_ext' (f := χ.comp (level f t n))
    (by rw [AlgHom.comp_assoc, level_C, b]; ext; simp) (by simp [level_X, c, hτ]))⟩

theorem level_circle (h : IsPerfDisc f t Z' Z) (n) (hr : r ∈ Ioo 0 1) : ∃ ρ > 0,
    Pt.comap (level f t n) '' (Z' ∩ {y | y (t 1) ≤ r}) = Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X ≤ ρ} ∧
    Pt.comap (level f t n) '' (Z' ∩ {y | y (t 1) = r}) = Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X = ρ} ∧ ∀ k ψ, deRhamComplex.Closed Z (k - 1) ψ →
    deRhamComplex.Exact (Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X = ρ}) k (AlexanderSpanierDeRhamCochain.map CAlgHom ψ * AlexanderSpanierDeRhamCochain.dlog (r / 2) (X ^ p ^ n) - AlexanderSpanierDeRhamCochain.map CAlgHom ((p : ℂ_[p]) ^ n • ψ) * AlexanderSpanierDeRhamCochain.dlog (ρ / 2) X) := by
  have ne := NeZero.ne (p ^ n)
  obtain ⟨ρ, pos, rfl⟩ : ∃ ρ > 0, ρ ^ p ^ n = r := ⟨_, Real.rpow_pos_of_pos hr.1 _, Real.rpow_inv_natCast_pow hr.1.le ne⟩
  have im (A : Set (Pt p R[X])) (le : ∀ y ∈ A, y X ≤ ρ) : Pt.comap (level f t n) '' (Z' ∩ Pt.comap (level f t n) ⁻¹' A) = Pt.comap CAlgHom ⁻¹' Z ∩ A := by
    have := (pow_lt_one_iff_of_nonneg pos.le ne).1 hr.2
    rw [image_inter_preimage, h.image_level]; grind
  simp only [← level_pow (f := f) (t := t) n, map_pow, pow_le_pow_iff_left₀ (Pt.nonneg _ _) pos.le ne, pow_left_inj₀ (Pt.nonneg _ _) pos.le ne]
  refine ⟨ρ, pos, im {y | y X ≤ ρ} fun _ => id, im {y | y X = ρ} fun _ => le_of_eq, fun k ψ c => ?_⟩
  simpa [mul_sub] using (dlog_exact (Z := Pt.comap CAlgHom ⁻¹' Z ∩ {y | y X = ρ}) (a := X ^ p ^ n) (b := X) (c := 1) (m := 1) (n := p ^ n)
    (half_pos hr.1) (half_pos pos) (by simp +contextual [pos])).base_mul (f := CAlgHom) (by rw [inter_univ]; exact proper_closed proper_disc IsLine.circle) (fun _ m => m.1) c

theorem isLine (h : IsPerfDisc f t Z' Z) : IsLine f (t 1) Z' Z (Ioo 0 1) := by
  have pr (r) (hr : r ∈ Ioo 0 1) : IsProper f (Z' ∩ {y | y (t 1) ≤ r}) Z := by simpa [PerfectoidKunneth.ann] using PerfectoidKunneth.proper_ann h 0 hr
  have pc (r hr) := proper_closed (pr r hr) IsLine.circle
  have A := isLine_affine h.base
  refine ⟨h.base, fun _ => And.left, fun _ m => Ioo_subset_Ioo_right m.2.le, fun y m => (exists_between (h.lt y m)).imp
    fun _ l => ⟨⟨(y.nonneg _).trans_lt l.1, l.2⟩, l.1⟩, pr, fun r hr k ω c => ?_, fun r hr k ω c => ?_, fun r hr k φ ψ a b e => ?_⟩
  · obtain ⟨n, η, c, e⟩ := (h.exists_level inter_subset_left (pr r hr) c).exists
    obtain ⟨ρ, pos, im, -⟩ := h.level_circle n hr
    obtain ⟨φ, a, q⟩ := A.disc ρ pos k η (im ▸ c); rw [← im] at q
    exact ⟨φ, a, by simpa [AlexanderSpanierDeRhamCochain.map_map, level_C] using e.add (q.map (proper_onto (pr r hr) (level_C n)))⟩
  · obtain ⟨n, η, c, e⟩ := (h.exists_level inter_subset_left (pc r hr) c).exists
    obtain ⟨ρ, pos, -, im, lg⟩ := h.level_circle n hr
    obtain ⟨φ, ψ, a, b, q⟩ := A.surj ρ pos k η (im ▸ c)
    have b := b.smul ((p : ℂ_[p]) ^ n)⁻¹
    have q := q.sub (lg k _ b); rw [← im, smul_inv_smul₀ (NeZero.ne _), sub_sub, add_add_sub_cancel] at q
    exact ⟨φ, _, a, b, by
      simpa only [map_sub, map_add, map_mul, AlexanderSpanierDeRhamCochain.map_map, level_C, AlexanderSpanierDeRhamCochain.map_dlog, level_pow, sub_add_sub_cancel] using e.add (q.map (proper_onto (pc r hr) (level_C n)))⟩
  obtain ⟨T, _, _, g, E, d, x, L, iso, hx, hd⟩ := h.exists_lim inter_subset_left (pc r hr)
  have pg := proper_image (pc r hr) L.lim
  have c := closed_mul (b.map pg) subset_rfl (dlog_cocycle (r := r / 2) (a := x) (forall_mem_image.2 (by simp +contextual [hx, hr.1]))) fun _ m => (m.2 m.1).elim
  rw [sub_add_cancel] at c
  obtain ⟨n, q⟩ := (L.exact ((bd_map a.1).add ((bd_map b.1).imp fun _ n => AlexanderSpanierDeRhamCochain.null_mul n _)) (((iso.deRham_bijective_of_isIso (proper_space pg h.base) k).exact _ ((a.map pg).add c)).1
    (by simpa only [map_add, map_mul, AlexanderSpanierDeRhamCochain.map_map, L.lim, AlexanderSpanierDeRhamCochain.map_dlog, hx]))).exists
  obtain ⟨ρ, pos, -, im, lg⟩ := h.level_circle n hr
  have := proper_onto (proper_image (pc r hr) (level_C (t := t) n)) (hd n).2; rw [image_image, im] at this
  exact (A.inj ρ pos k φ _ a (b.smul (p ^ n))
    (by simpa only [map_add, map_mul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_dlog, hd, add_sub_assoc, sub_sub_cancel] using (q.map this).sub (lg k ψ b))).imp_right
    fun e => by simpa [NeZero.ne p] using e.smul ((p : ℂ_[p]) ^ n)⁻¹
end IsPerfDisc
end ArtinSoluble.L.BerkovichSpaces
