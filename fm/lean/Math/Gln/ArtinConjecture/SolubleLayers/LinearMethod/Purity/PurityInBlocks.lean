import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.Cone
namespace ArtinSoluble.L.Purity₂.Sys
open Gen
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] {Z : Sys p C} {L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ} {b h : Z.B.S}

theorem pureAt (hχ : Z.Twist L S χ) (c : Z.B.Coupled L (Z.z L S χ) b h) (ne : Z.place b ∉ (Z.place h).prime L) {x} (hx : Inv L x) :
    Z.B.PureAt L χ b (Z.z L S χ) x := by
  have := charZero p C
  have := fin hχ.ok
  refine fun φ φ' e e' a a' d d' => by_contra fun n => ?_
  have hv := Z.place_mem h
  have le := (Z.reach hχ.ok).le
  obtain ⟨W⟩ := Z.exists_wreath hχ.ok hv
  obtain ⟨k, -⟩ := layers W hv
  have ok : Z.Ok W.L₁ := by
    obtain ⟨N, o, -, -, -, m⟩ := (W.cone _ 0 _ W.level ⟨by simp, continuousOn_const, by simp⟩ (by simp [TrivAt]) rfl).2 0
    exact Z.admissibleMono o (fun g i => ((m g).1 i).1.1) ((Z.reach hχ.ok).tail ⟨k.le, k.ab⟩)
  have ns : ∀ s : Z.B.S, NonSplit W.L₁ L s := fun s l m => orb_mono inf_le_left (nonSplit_inf_wreath W s l m)
  have nv : NonSplit W.L₁ L (Z.place h) := fun l m => (ns h l m).imp fun _ => And.imp_right smul_iff.1
  have eq : Z.at W.L₁ (Z.place h) = Z.at L (Z.place h) := congrArg (Z.place ⁻¹' ·) ((orb_mono k.le).antisymm fun _ ⟨l, m, e⟩ => e ▸ nv l m)
  obtain ⟨T, ψ, -, -, -, t, ⟨reg, sub⟩, mx, im⟩ := exists_of_ev hχ (((ev_regular hχ ok k.gal W.level (k.unr le_rfl)).and (ev_sub hχ (W.level.mono le))).and
    (((polynomialWitness_mixed le_rfl).ev_one hχ (mixed (Z.isForm hχ) c)).and ((polynomialWitness_impure le_rfl).ev_one hχ ⟨_, _, _, _, _, hx, a, a', d, d', n⟩)))
  have up := above (b := b) (h := h) (reg.tower t ok k.gal) k.ab ns
  simp only [mul_one] at up
  obtain ⟨x, P, hx, ⟨y, hy, n⟩, dec⟩ := encode t.isChar (at_smul (v := Z.place h) Z) (Place.mem_prime_self _ _) ne
    (poly (Z.isForm (twist_restrict_of_wide t ok reg.1 k.le)) k.le) (up.1 mx) (up.2 im)
  refine n (Z.boundary t ok reg.1 k.gal (k.index.trans (pow_one p)) hv nv _ x P (fun i => ⟨(hx i).1.mono k.le, eq ▸ (hx i).2⟩) W.y
    (hmono W.y_hom le_rfl sub) W.y_triv (fun T' η y' θ l s tor hom tv fo θ1 y hy => by_contra fun n => ?_) y fun i => ⟨(hy i).1.mono k.le, eq ▸ (hy i).2⟩)
  have w := twist_mul_of_toral (twist_mono_level t l s) tor
  obtain ⟨pl, inv, no⟩ := cone w W hv l (sub.trans s) (twist_restrict_of_wide w ok (Z.wide_mono reg.1 ok ok le_rfl s) k.le) hom tv fo θ1 rfl
  choose z iz oz ez using fun i => inv (y i) (hy i).1 (eq ▸ (hy i).2)
  simp only [fun t i => ez t _ ((hx i).1.mono k.le)] at n
  obtain ⟨im, h', m, mx⟩ := dec _ _ z pl w.isChar (fun g i e => by
    obtain ⟨_, _, _, _, -, tv, rfl⟩ := tor
    simp [tw, tv _ ⟨Z.place_mem b, ne⟩ g ((Z.smul_eq _ _).1 e) i]) (fun i => ⟨iz i, oz i⟩) n
  exact no b ne h' m mx im

theorem gaussian (hχ : Z.Twist L S χ) {T : Set Z.B.S} (c : ∀ s ∈ T, Z.B.Coupled L (Z.z L S χ) s h) (hb : b ∈ T)
    (ne : Z.place b ∉ (Z.place h).prime L) : Z.B.Gaussian L χ T (Z.z L S χ) := by
  have := charZero p C
  have := fin hχ.ok
  by_contra no
  obtain ⟨n, glue⟩ := PreBlocks.Tower.gaussian Z.B L
  obtain ⟨S₁, y, l, hom, one, fld⟩ := Z.exists_tower hχ.ok
  obtain ⟨N, ok, mem⟩ := fld n
  have := fin ok
  have k : Layer N L S₁ y n := ⟨hom, (one _ (Z.place_mem h)).imp fun _ a => ⟨a.1.2, a.2⟩, mem⟩
  have ns : ∀ s : Z.B.S, NonSplit N L s := fun s => nonSplit fun a i => by
    obtain ⟨g, m, e⟩ := one _ (Z.place_mem s)
    have j := pow_mem m ((y a).appr n)
    exact ⟨_, j.1, (mem _).2 ⟨mul_mem i (L.inv_mem j.2), by
      rw [hsub hom i j.2, hpow hom m.2, e, nsmul_one]; exact Ideal.mem_span_singleton.1 ((y a).appr_spec n)⟩⟩
  obtain ⟨_, v, m, -, sur⟩ := Z.B.exists_slot_reps L T
  obtain ⟨S', ψ, -, -, -, t, reg, no, cp⟩ := exists_of_ev hχ ((ev_regular hχ ok k.gal l (k.unr le_rfl)).and ((polynomialWitness_not_gaussian.ev_one hχ no).and
    (Filter.eventually_all.2 fun i => k.ev (ν := 1) (b := v i) (h := h) hχ l
      (by simpa only [mul_one] using (polynomialWitness_mixed le_rfl).ev_one hχ (mixed (Z.isForm hχ) (c _ (m i)))) le_rfl)))
  replace cp : ∀ η, CharOf N L η → ∀ s ∈ T, Z.B.Coupled L (Z.z L S' (χ * ψ * η)) s h := fun η c s m => by
    obtain ⟨i, o⟩ := sur s m
    simpa only [PreBlocks.Coupled, orb_eq o, one_mul] using (cp i η c).coupled
  have tow := reg.tower t ok k.gal
  obtain ⟨x, y, z, hx, hy, hz, o⟩ := ((above tow k.ab ns).1 (mixed (by simpa only [mul_one] using Z.isForm t) (cp 1 .one b hb))).coupled
  have := glue N _ _ T h tow k.ab (k.index ▸ (odd Z).pow) (k.index ▸ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) ns
    
  simp only [mul_one] at this o
  replace this := this (fun _ => pureAt (h := b) (twist_restrict_of_wide t ok reg.1 k.le) (.symm ⟨x, y, z, hx.mono k.le, hy.mono k.le, hz.mono k.le, by
      simpa only [Glue.orb_eq_of_nonSplit (ns _) le_rfl k.le] using o⟩) fun m => ne (orb_symm (orb_mono k.le m))) cp
  exact no (by simpa only [mul_one] using this)

end ArtinSoluble.L.Purity₂.Sys
