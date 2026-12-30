import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.FormComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.AscentInfinity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
open Filter NumberField Z.Form.FC
open Z (Form ofRoots resDeg)
open ArtinGaloisProofs.F8T_tower hiding iso_trans exists_frob
open Main.LayerFamilies (pl ovDeg)
open ArtinGalois.Fam (SatAt IsAlmostSphericalCuspForm HasEmbeddingParameter rs)
open ArtinGalois.Aut (HasFiniteLocalParameter)
open LocalCorrespondence (WD lf)
open LocalCorrespondence.LF (deg)
variable {π π₁ : Form} {K : IntermediateField ℚ Qb} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {v : QPlace}

theorem ins : ArtinGalois.Fam.AutomorphicInputs := Partner.moreF.ins
theorem par_iff {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {w V} : HasFiniteLocalParameter r w π.f.φ V ↔ π.IsPar w V := by
  refine ⟨fun ⟨σ, l, i⟩ => ⟨a, ε, r, σ, L, l.2, i⟩, fun h => ?_⟩
  obtain ⟨U, σ, l, i⟩ := ((ins.smo _ _ _ π.f.pos (cu π)).1 a ε r L w).1
  exact ⟨σ, l, iso_trans i (Form.IsPar.unique ⟨a, ε, r, σ, L, l.2, i⟩ h)⟩

theorem satAt_iff {w V a} (h : π.IsPar w V) : SatAt w π.f.φ a ↔ V.Unr ∧ ∀ Φ, deg Φ = -1 → (V.ρ Φ).charpoly.roots = a := by
  obtain ⟨_, _, _, L⟩ := llc.2.2.1
  exact ((ins.smo _ _ _ π.f.pos (cu π)).1 _ _ _ L w).2.2 V a ((par_iff L).2 h)

theorem unr_iff : π.Unr v ↔ ∃ a, SatAt (π.pl v) π.f.φ a := by
  refine ⟨fun ⟨V, h, u⟩ => ?_, fun ⟨a, s⟩ => (π.exists_isPar _).imp fun V h => ⟨h, ((satAt_iff h).1 s).1⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_frob (lf (π.pl v))
  exact ⟨(V.ρ Φ).charpoly.roots, (satAt_iff h).2 ⟨u, fun Ψ d => by
    rw [show V.ρ Ψ = V.ρ Φ from Matrix.ext_iff_mulVec.2 fun y => act_congr (u.2.ge trivial) (d.trans hΦ.symm)]⟩⟩

theorem euler_sat {w a} (s : RamanujanSelberg.Sat w π.f.φ a) : π.euler w = ofRoots (a.map (cq π w * ·)) := Polynomial.funext fun t => by
  obtain ⟨V, h⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := exists_frob (lf w)
  obtain ⟨u, e⟩ := (satAt_iff h).1 (satAt_of_sat (cu π) s)
  rw [h.eval_euler hΦ, det_unr u, e Φ hΦ]
  simp only [eval_ofRoots, Multiset.map_map, Function.comp_def, mul_assoc, cq]

theorem exists_parameter_of_cuspidal [IsTotallyComplex K] (pos : 0 < n) (c : IsAlmostSphericalCuspForm φ) (σ) : ∃ P, HasEmbeddingParameter σ φ P := by
  classical
  obtain ⟨P, h, -⟩ := (ins.smo _ _ _ pos c).2.1 _ (IsTotallyComplex.isComplex (.mk σ))
  refine ⟨if σ = (InfinitePlace.mk σ).embedding then P else P.map fun x => (-x.1, x.2), fun w cx => ⟨fun e => ?_, fun e => ?_⟩⟩ <;>
    obtain rfl : .mk σ = w := by simp [e]
  · rwa [if_pos e]
  · rw [if_neg fun k => IsTotallyComplex.complexEmbedding_not_isReal _ (e.symm.trans k)]; simpa using h

variable [IsTotallyComplex π.K]
namespace Up
variable (U : Up π)

theorem ex : IsExactBaseChange₃ U.tw.le π.f.φ U.φ := ex_tower ins π.f.pos U.tw _ _ U.bc

theorem inf (σ) : HasInf U.φ σ ((π.weights (rs U.tw.le σ)).1.map fun k : ℤ => (k : ℂ) - π.x) := by
  have := isTotallyComplex_of_le₉ U.tw.le
  obtain ⟨P, h⟩ := exists_parameter_of_cuspidal π.f.pos (cu π) (rs U.tw.le σ)
  obtain ⟨Q, hQ⟩ := π.exists_isCusp
  obtain ⟨ψ, c, s, i⟩ := hasInf π.f.pos (cu π) h
  rw [← hQ.inf, (link (P := Q) π.f.pos c ((s.and hQ.sat).mono fun _ k => k.1 _ k.2)).2 _ _ i]
  exact hasInf π.f.pos (cu_and_cu_of_baseChange U.bc).2 ((U.ex.2.1 σ P).1 h)

@[reducible] def form : Form := ⟨U.K, ⟨π.f.n, π.f.pos, U.φ, U.bc.2.1⟩, π.x, π.odd, U.bc.2.2.2.1, _, U.inf⟩

theorem isBC : π.IsBC U.form := by
  refine ⟨IntermediateField.fixingSubgroup_antitone U.tw.le, ?_⟩
  filter_upwards [(Main.LayerFamilies.tendsto_place_cofinite π.K).eventually π.sph, (Main.LayerFamilies.tendsto_place_cofinite U.K).eventually U.bc.2.2.2.2] with v ⟨a, s⟩ h
  refine ⟨_, euler_sat (w := π.pl v) s, (euler_sat (π := U.form) (w := U.form.pl v) (h _ (resDeg U.form.G v / resDeg π.G v) a (ovDeg U.tw.le v) s)).trans ?_⟩
  simp only [Multiset.map_map, Function.comp_def, mul_pow, cq_pow_resDeg_div (π₁ := U.form) U.tw.le]; rfl

theorem unr (u : π.Unr v) : U.form.Unr v := (unr_iff.1 u).elim fun a s => unr_iff.2 ⟨_, U.ex.1 _ _ _ a (ovDeg U.tw.le v) s⟩

theorem isRes {w w₁ V T} (ov : ArtinGalois.Fam.PlaceLiesAbove w₁ w) (h : π.IsPar w V) (d : Diag V) (k : U.form.IsPar w₁ T) : ∃ e, ArtinGalois.Fam.EOv U.tw.le e ∧ V.IsRes e T := by
  obtain rfl := eq_placeUnder_of_liesOver U.tw.le ov
  obtain ⟨_, _, _, L⟩ := llc.2.2.1
  exact (exists_over_ext U.tw.le w₁).imp fun e o => ⟨o, (U.ex.2.2 _ w₁ rfl fun _ _ _ L _ k => d.isSum (h.unique ((par_iff L).1 k))).2
    _ _ _ L e o V T ((par_iff L).2 h) ((par_iff (π := U.form) L).2 k)⟩

theorem res {V} (h : π.IsPar (π.pl v) V) (d : Diag V) :
    ∃ T, U.form.IsPar (U.form.pl v) T ∧ ∃ e, ArtinGalois.Fam.EOv U.tw.le e ∧ Res e (resDeg U.form.G v / resDeg π.G v) V T := by
  obtain ⟨T, k⟩ := U.form.exists_isPar (U.form.pl v)
  obtain ⟨e, o, r⟩ := U.isRes (w := π.pl v) (w₁ := U.form.pl v) Main.LayerFamilies.place_lies_over_place h d k
  obtain ⟨T', i, r⟩ := d.res (q_pow (π₁ := U.form) U.tw.le v) (Nat.pos_of_ne_zero (Main.LayerFamilies.deg_ne (ovDeg U.tw.le v))) r
  obtain ⟨a, ε, c, σ, L, l, j⟩ := k
  exact ⟨T', ⟨a, ε, c, σ, L, l, iso_trans j i⟩, e, o, r⟩

theorem toralAt {e} : ToralAt π v e → ToralAt U.form v e := fun ⟨_, h, N, d, x⟩ => by
  obtain ⟨T, k, _, -, d, r⟩ := U.res h ⟨N, d⟩
  exact ⟨T, k, d.1, d.2, fun w z => (r w).elim fun u k => (congrArg (· ^ e) k.2.1).trans (x u (by rw [k.1, z, mul_zero]))⟩

theorem mid {A} (a : PrimeDegreeTower π.K A) (b : PrimeDegreeTower A U.K) : ∃ T : Up π, T.K = A := by
  generalize e : U.K = E at b
  induction b generalizing U with
  | refl => exact ⟨U, e⟩
  | @tail D _ b s ih =>
    have t : PrimeDegreeTower π.K D := by
      clear ih s
      induction b with | refl => exact a | tail _ s ih => exact ih.tail s
    have := numberField_of t.fd
    subst e
    obtain ⟨l, pr, c⟩ := s
    obtain ⟨φ, h, -⟩ := exists_baseChange_factorization ins.iso ins.js pr t c π.f.pos U.bc
    exact ih ⟨D, t, φ, h⟩ rfl
end Up

theorem exists_up (bc : π.IsBC π₁) (tw : PrimeDegreeTower π.K π₁.K) : ∃ U : Up π, U.form = π₁ := by
  have key : ∀ᶠ v in Z.almostAll, ∀ a b, RamanujanSelberg.Sat (π.pl v) π.f.φ a → RamanujanSelberg.Sat (π₁.pl v) π₁.f.φ b → ofRoots (b.map (cq π₁ (π₁.pl v) * ·)) =
      ofRoots ((a.map (· ^ (resDeg π₁.G v / resDeg π.G v))).map (((lf (π₁.pl v)).q : ℂ) ^ (-π.x : ℂ) * ·)) := bc.frob.mono fun v ⟨c, e, f⟩ a b s t => by
    rw [← euler_sat t, f, Z.ofRoots_pow_congr (e.symm.trans (euler_sat s)) (bc.deg_ne_zero v)]
    simp only [Multiset.map_map, Function.comp_def, mul_pow, cq_pow_resDeg_div tw.le]
  have eq : π₁.f.n = π.f.n ∧ π₁.x = π.x := by
    obtain ⟨N, h⟩ := Z.PartialLFunctionIdentity.ae_iff.1 (key.and (((Main.LayerFamilies.tendsto_place_cofinite _).eventually (unitary π)).and ((Main.LayerFamilies.tendsto_place_cofinite _).eventually (unitary π₁))))
    obtain ⟨_, le, pr⟩ := N.exists_infinite_primes
    obtain ⟨v, rfl⟩ := QPlace.exists_char_eq pr
    obtain ⟨e, ⟨a, s, a1⟩, b, t, b1⟩ := h v le
    refine (scale_eq (one_lt_q _) b1 ?_ (e a b s t) (t.1.trans_ne π₁.f.pos.ne')).imp_left fun k => t.1.symm.trans (k.trans ((Multiset.card_map _ _).trans s.1))
    rw [Multiset.prod_map_pow, Multiset.map_id', norm_pow, a1, one_pow]
  have sat : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat (pu tw.le w) π.f.φ a → RamanujanSelberg.Sat w π₁.f.φ (a.map (· ^ dg tw.le w)) := by
    obtain ⟨N, h⟩ := Z.PartialLFunctionIdentity.ae_iff.1 key
    filter_upwards [π₁.sph, (Ideal.finite_factors (I := Ideal.span {(N.factorial : 𝓞 π₁.K)}) (by simp [N.factorial_ne_zero])).compl_mem_cofinite] with w ⟨b, t⟩ big a s
    obtain ⟨v, rfl⟩ := Main.LayerFamilies.place_surjective₃ w
    obtain ⟨e, f⟩ := ovDeg_eq tw.le (ovDeg tw.le v)
    rw [← e] at s
    have := h v (le_of_not_ge fun le => big (Ideal.dvd_span_singleton.2 (Main.LayerFamilies.natCast_mem_place_iff.2 ((v.natCast_mem_iff _).2 (Nat.dvd_factorial v.char_prime.pos le))))) a b s t
    rw [← eq.2] at this
    rw [Multiset.map_injective (mul_right_injective₀ (cq_ne_zero π₁ (π₁.pl v))) (Main.LayerFamilies.ofRoots_inj this (by simp only [Multiset.card_map, s.1, t.1, eq.1]))] at t
    rw [← f]; exact t
  clear key bc
  obtain ⟨P, h⟩ := π₁.exists_isCusp
  obtain ⟨K, ⟨n, _, φ, c⟩, x, _, sp, k, _⟩ := π₁
  obtain ⟨rfl, rfl⟩ : n = π.f.n ∧ x = π.x := eq
  let U : Up π := ⟨K, tw, φ, baseChange_of_eventually_satake_pow tw.le (cu π) ⟨c, sp⟩ sat⟩
  have : U.form.weights = k := funext fun σ => Finset.val_injective (Multiset.map_injective (f := fun k : ℤ => (k : ℂ) - π.x) (fun a b => by simp)
    ((Form.IsCusp.inf (π := U.form) (P := P) ⟨h.1, h.2⟩ σ).symm.trans (h.inf σ)))
  exact ⟨U, (Form.mk.injEq ..).mpr ⟨rfl, .rfl, rfl, heq_of_eq this⟩⟩

theorem up_of_ram {E} (tw : PrimeDegreeTower π.K E) (tot : ∀ g ∈ π.G, ∃ i ∈ v.I, i * g ∈ E.fixingSubgroup) {V} (h : π.IsPar (π.pl v) V) (d : Diag V)
    (most : π.f.n < 2 * (unramifiedIndices V).card) : ∃ U : Up π, U.K = E := by
  induction tw with
  | refl => exact ⟨⟨π.K, .refl, π.f.φ, baseChange_of_eventually_satake_pow le_rfl (cu π) (cu π) (.of_forall fun w a => by simp only [placeUnder_refl_and_residueDegree_refl w, pow_one, Multiset.map_id', imp_self])⟩, rfl⟩
  | @tail A E t s ih =>
    have := numberField_of (t.tail s).fd
    obtain ⟨l, pr, c⟩ := id s
    have le := IntermediateField.fixingSubgroup_antitone c.1
    obtain ⟨U, rfl⟩ := ih fun g m => (tot g m).imp fun _ k => ⟨k.1, le k.2⟩
    have := isTotallyComplex_of_le₉ t.le
    obtain ⟨σ, η, a, b, ker⟩ := step_data pr c
    have u := (cu_and_cu_of_baseChange U.bc).2
    refine (((ins.bc U.K E c.1 l σ η pr c a b ker _ π.f.pos).1 U.φ u).2 fun self => ?_).elim fun φ k => ⟨⟨E, t.tail s, φ, baseChange_trans₅ t.le c.1 U.bc k⟩, rfl⟩
    obtain ⟨i, I, m⟩ := tot σ (U.isBC.le a)
    have iA : i ∈ U.K.fixingSubgroup := (mul_mem_cancel_right a).1 (le m)
    obtain ⟨W⟩ : Nonempty (Z.Weil U.K v (U.form.pl v)) := Z.Weil.nonempty _ _
    obtain ⟨w, z, rfl⟩ := W.inertia i ⟨I, iA⟩
    obtain ⟨T, k, _, -, r⟩ := U.res h d
    obtain ⟨_, _, _, L⟩ := llc.2.2.1
    obtain ⟨T', k', -, e⟩ := ((ins.tw U.K _ U.φ u).2.2.2.1 η U.φ ((congrArg IsOpen (Set.ext ker)).mpr (E.fixingSubgroup_isOpen.preimage continuous_subtype_val))
      u self).2 _ _ _ L _ T ((par_iff (π := U.form) L).2 k)
    exact b ((mul_mem_cancel_left ((ker ⟨_, iA⟩).1 (Units.ext (r.1.twist (most.trans_le (Nat.mul_le_mul_left 2 (Finset.card_le_card r.subset)))
      (k.unique ((par_iff (π := U.form) L).1 k')) z (e W.i w ⟨_, iA⟩ W.isOver (W.img w)))))).1 m)

end ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters
