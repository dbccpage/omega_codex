import Gln.GaussianModel.AllRanks.Twisted.Lang.Limit

namespace Grand.Twisted.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Mirror Lin.Sub Far Function MeasureTheory
open RankTwoForms.Planes hiding Frame
open Finset hiding mem_pow mem_inf
open ZMod (toCircle)
noncomputable section
set_option linter.unusedSectionVars false

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {m : Crossings W n} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type}
  [MulAction (Addr n) P] [Points (Addr n) P] {C : Maass.Curve Ω (Addr n) P} [C.IsAdditive] {v : C.Var} (s : Setting m v) {t : ℝ} {χ : PhaseProfile (Addr n)} {ψ : Profile (Addr n)}

def plane (χ : PhaseProfile (Addr n)) (i : m.I) (b : ZMod (m.p i) × ZMod (m.p i)) : ℝ := share (m.c i) s.T.width (χ · (toCircle b.2)) b.1

def jets (χ : PhaseProfile (Addr n)) : Ω.Map Unit Unit := s.op fun i => jetsSq _ (s.plane χ i)

theorem plane_nonneg (χ i) : 0 ≤ s.plane χ i := fun _ => div_nonneg (orders_nonneg _ (by simp) _) (mul_pos s.pos (density_pos _)).le

theorem plane_le (l : ∀ u z, χ u z ≤ t) : ∀ᶠ i in m.𝒰, ∀ b, s.plane χ i b ≤ t / (s.T.width * density (m.c i).g) :=
  let ⟨_, k, h⟩ := χ.exists_compact; (eventually_share_le m k s.pos).mono fun _ e _ => e _ _ _ (h _) ((χ.nonneg 1 1).trans (l ..)) fun _ => l ..

theorem hasRank_plane (l : χ.mass < s.T.width) : HasRank (s.plane χ) (χ.mass / s.T.width) := by
  obtain ⟨K, k, h⟩ := χ.exists_compact
  obtain ⟨t, le⟩ := χ.eventually_le.exists
  have r : Tendsto (fun i => (∑ b, s.plane χ i b) / (m.p i : ℕ)) m.𝒰 (𝓝 (χ.mass / s.T.width)) :=
    ((tendsto_plane m (f := fun u => χ (shift u)) (by fun_prop) k h).div_const _).congr fun i => by simp only [plane, share, ← sum_div]; ring
  refine ⟨?_, r⟩
  filter_upwards [s.plane_le le, eventually_div_le_one m t s.pos, r.eventually_le_const ((div_lt_one s.pos).2 l)] with i a b c
  exact ⟨s.plane_nonneg χ i, fun _ => (a _).trans b, (div_le_one (mod_cast (m.p i).2.pos)).1 c⟩

theorem low_plane (p : 0 < t) (l : ∀ u z, χ u z ≤ t) : ∀ᶠ i in m.𝒰, (jetsSq (s.Q i) (s.plane χ i)).Low (s.Q' i) (2 * t / s.g.T.width) ∧
    (∀ ρ, (lowSq (s.Q i) (s.plane χ i) ρ).Low (s.Q' i) (2 * t / s.g.T.width)) ∧
      ∀ g : ∀ k : deepScale τ (m.p i), _ → Polynomial (Polynomial (Digits k)), (∀ k b, g k b ∈ tame (A := Polynomial (Polynomial (Digits k))) (m.p i) (.C .X) .X 0) →
        (mulSq (s.Q i) (s.plane χ i) g).Low (s.Q' i) (2 * t / s.g.T.width) := (s.plane_le l).mono fun i l => by
  have := s.pos; have := s.pos'; have := (s.B i).pos; have := density_pos (m.c i).g; have := density_pos (m.c i).h
  exact (s.B i).low_jets l (by positivity) (by rw [s.scale_eq, ← (m.c i).density_mul]; field_simp; norm_num)

def rest (ψ : Profile (Addr n)) (i : m.I) (_ : ZMod (m.p i)) : ℝ := 1 - ∑ j, share (m.c i) s.T.width ψ j

def mulFlat (ψ : Profile (Addr n)) : Ω.Map Unit Unit := s.op fun i => flatSq _ (share (m.c i) s.T.width ψ)

theorem fibre_mulFlat (ψ) : s.g.fibre (s.mulFlat ψ).graph := s.fibre_op fun _ => const_flatSq
theorem mass_flat (ψ : Profile (Addr n)) : (PhaseProfile.flat ψ).mass = ψ.mass := by simp [PhaseProfile.mass, ψ.mass_eq_integral]

section
variable (l : ψ.mass < s.T.width)
include l

theorem sum_share_le : ∀ᶠ i in m.𝒰, ∑ j, share (m.c i) s.T.width ψ j ≤ 1 := (tendsto_share m _ ψ).eventually_le_const ((div_lt_one s.pos).2 l)

theorem hasRank_rest : HasRank (s.rest ψ) (1 - ψ.mass / s.T.width) := by
  refine ⟨(s.sum_share_le l).mono fun i l => ?_, ((tendsto_share m _ ψ).const_sub 1).congr fun i => by simp [rest, -sum_sub_distrib, NeZero.ne]⟩
  have : s.rest ψ i ≤ 1 := fun _ => sub_le_self _ (Fintype.sum_nonneg (share_nonneg _ s.pos ψ))
  exact ⟨fun _ => sub_nonneg.2 l, this, (sum_le_sum fun j _ => this j).trans (by simp)⟩

theorem injective_mulFlat : ∀ x ∈ s.space (s.rest ψ), s.mulFlat ψ x = 0 → x = 0 :=
  s.injective (s.hasRank_rest l) ((s.sum_share_le l).mono fun _ l => (exists_flat_inv (share_nonneg _ s.pos ψ) l).imp fun _ => congrArg _)

theorem jets_mulFlat : s.jets (.flat ψ) * s.mulFlat ψ = 0 := by
  rw [jets, mulFlat, s.op_mul (c := 0), map_zero]
  filter_upwards [s.sum_share_le l, (s.hasRank_plane ((mass_flat ψ).trans_lt l)).light] with i l h
  rw [h.jets_flat (share_nonneg _ s.pos ψ) l, show s.plane (.flat ψ) i = (share (m.c i) s.T.width ψ ·.1) from rfl, mulSq_flat, zero_mul, Pi.zero_apply]

end

theorem eventually_split {S : Set (PhaseProfile (Addr n))} (f : S.Finite) (l : ∀ χ ∈ S, χ.mass < s.T.width) (low : ∀ χ ∈ S, ∀ u z, χ u z ≤ s.g.T.width / 4) {δ} (p : 0 < δ) :
    ∀ᶠ α in thin (Addr n), ∀ᶠ ξ in cocompact (Addr n), ∀ᶠ i in m.𝒰, letI γ := share (m.c i).swap s.g.T.width (dualProfile (α.about ξ))
    letI U := (s.B i).line.polys Unit (∑ c, γ c)
    ∃ Φ : {Φ : (m.𝕜 i).k.Map Unit Unit // On ((s.B i).sites ∪ (s.B i).new) Φ.graph}, Φ.1.range ≤ U ∧ U ⊓ (s.B i).fibre.polys Unit (1 - δ) ⊓ Φ.1.ker ≤ ⊥ ∧
      ∀ χ ∈ S, U ⊓ (s.B i).fibre.polys Unit (1 - δ) ⊓ ((s.B i).op (jetsSq _ (s.plane χ i))).preimage ((s.B i).line.residueOrderPolys 1 γ) ≤
        Φ.1.preimage ((s.B i).fibre.residueOrderPolys 1 (share (m.c i) s.T.width ((χ.profileAtFrequency ξ).lower δ))) := by
  have w := s.pos; have w' := s.pos'
  obtain ⟨N, u, lines⟩ := eventually_lines m f p
  filter_upwards [(tendsto_comap.mono_left inf_le_left : Tendsto _ (thin (Addr n)) _).eventually (eventually_smallSets_subset.2
    (prod_mem_nhds ((shift (V := Fin n → 𝔸)).symm.continuous.tendsto 1 u) (ge_mem_nhds (show 0 < δ * s.T.width / 2 by positivity)))),
    tendsto_mass_thin.eventually_lt_const (half_pos w')] with α small mass
  filter_upwards [shift.symm.isClosedEmbedding.tendsto_cocompact.eventually lines] with ξ lines
  have one (ψ : Profile (Addr n)) : ∀ᶠ i in m.𝒰, share (m.c i) s.T.width ψ ≤ 1 := let ⟨t, h⟩ := (PhaseProfile.flat ψ).eventually_le.exists
    ((s.plane_le h).and (eventually_div_le_one m t w)).mono fun _ h j => (h.1 (j, 0)).trans h.2
  have ab u : α.about ξ (shift u) = α (shift (u - shift.symm ξ)) := about_shift α (shift.symm ξ) u
  filter_upwards [lines, f.eventually_all.2 fun χ m => (s.hasRank_plane (l χ m)).light.and ((s.low_plane (by positivity) (low χ m)).and (one ((χ.profileAtFrequency ξ).lower δ))),
    (tendsto_share m.swap s.g.T.width (dualProfile (α.about ξ))).eventually_le_const (u := 2⁻¹) (by simp [div_lt_iff₀ w']; linarith),
    eventually_share_le m.swap ((dualProfile (α.about ξ)).hasCompactSupport.comp_homeomorph shift) w'] with i lines h sum le
  choose b lines using lines
  have := (s.B i).pos; have := density_pos (m.c i).g; have := density_pos (m.c i).h
  obtain ⟨Φ, o, r, inj, e⟩ := (s.B i).exists_split (t := 2 * (s.g.T.width / 4) / s.g.T.width) (θ := δ) (share_nonneg (m.c i).swap w' (dualProfile (α.about ξ))) (by positivity)
    ((add_le_add sum le_rfl).trans (by field_simp; norm_num)) (fun c => (mul_le_mul_of_nonneg_right (le (dualProfile (α.about ξ)) (δ * s.T.width / 2) c (subset_tsupport _) (by positivity)
      fun u => (ab (tw (shift.symm u))).trans_le ((eq_or_ne (α _) 0).elim (·.trans_le (by positivity)) fun n => (small ⟨_, n, rfl⟩).2)) (s.B i).pos'.le).trans_lt
        (by rw [s.scale_eq, show (m.swap.c i).g = (m.c i).h from rfl]; field_simp; norm_num)) b
  refine ⟨⟨Φ, o⟩, r, inj, fun χ x => e _ _ (h χ x).1 (h χ x).2.1.1 (h χ x).2.2 fun k j c g => ?_⟩
  obtain ⟨l, z, rfl⟩ := exists_of_orders _ (left_ne_zero_of_mul g.ne')
  exact div_le_div_of_nonneg_right (lines k χ x j l (small ⟨_, (ab _).symm.trans_ne z, rfl⟩).1) (by positivity)

theorem areJets {S : Set (PhaseProfile (Addr n))} (f : S.Finite) (l : ∀ χ ∈ S, χ.mass < s.T.width) (low : ∀ χ ∈ S, ∀ u z, χ u z ≤ s.g.T.width / 4) :
    s.g.AreJets s.T S s.jets where
  finite := f
  whole := rk_eq_card.1 (by simp [Frame.rk_K, s.unit_eq, s.pos.le, s.pos.ne'])
  pos := s.pos'
  fibre E := s.fibre_eq E ▸ s.fibre_lim fun _ => On.inl (Ordinary.Frame.on_residueOrderPolys _)
  low := low
  poly χ _ t p l := s.isPoly (by positivity) ((s.low_plane p l).mono fun _ => And.left)
  range χ x := have h := s.hasRank_plane (l χ x)
    ⟨_, s.fibre_space, s.mem_space (h.light.mono fun _ => Light.mul_jets), by rw [s.rk_space h, s.unit_eq, inv_mul_eq_div]⟩
  flat {ψ} x := by
    replace l := mass_flat ψ ▸ l _ x
    refine ⟨_, Class.HasMap.image (s.fibre_mulFlat ψ) (s.fibre_space (o := s.rest ψ)), Lin.Map.image_le_iff.2 fun x _ => by simpa using congr($(s.jets_mulFlat l) x), ?_⟩
    rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, rk_eq_zero.2 (bot_unique (a := _ ⊓ _) fun x m => s.injective_mulFlat l x m.1 (Lin.Map.mem_preimage.1 m.2)), s.rk_space (s.hasRank_rest l),
      s.T.rk_K_of_le l.le, s.unit_eq, sub_zero]
    field_simp [s.pos.ne']
  like δ p := (s.eventually_split f l low p).mono fun α h => h.mono fun ξ h => by
    obtain ⟨Φ, h⟩ := (@Filter.skolem _ _ (fun i => ⟨⟨1, Auto.one_mem _⟩⟩) _ _).1 h
    have := s.hasLim fun i => (Φ i).2
    have e : s.g.polys α.mass = s.lim fun i => (s.B i).line.polys Unit (∑ c, share (m.c i).swap s.g.T.width (dualProfile (α.about ξ)) c) :=
      (s.polys_eq _).trans (congrArg (s.emb ·) (ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_polys_le ..)
        (by simpa using ((tendsto_share m.swap s.g.T.width (dualProfile (α.about ξ))).const_sub (α.mass / s.g.T.width)).abs))))
    refine ⟨s.map fun i => (Φ i).1, s.lim fun i => (s.B i).fibre.polys Unit (1 - δ), ?_⟩
    simp only [graph_map, range_map, ker_map, e, ← Divisor.about_about, s.K_eq, s.fibre_eq, ← lim.eq_1 s, jets, op_eq, preimage_lim, lim_inf]
    exact ⟨s.const_lim, s.on_lim fun i => (Φ i).2, s.lim_mono (h.mono fun _ h => h.1), s.fibre_lim fun _ => On.inl (Ordinary.Frame.on_polys_unit _),
      ge_of_tendsto' s.tendsto_rk (by simp [rk_polys_unit, p.le, -tsub_le_iff_right]), (s.lim_mono (h.mono fun _ h => h.2.1)).trans (by simp [lim]),
      fun χ x => s.lim_mono (h.mono fun _ h => h.2.2 χ x)⟩

end
end Grand.Twisted.Setting
