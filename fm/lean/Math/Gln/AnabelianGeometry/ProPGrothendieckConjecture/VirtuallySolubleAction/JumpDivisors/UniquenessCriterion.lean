import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Subquotient.Sum

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open Module Submodule Finsupp
section
variable {p : ℕ} [Fact p.Prime] {O V : Type}
theorem exists_end_ts_eq_trace {S' S : Submodule ℂ_[p] (V → ℂ_[p])} {k : V → V} (a : ∀ c ∈ S', c ∘ k ∈ S') (b : ∀ c ∈ S, c ∘ k ∈ S) : ∃ A : End ℂ_[p] (S.map S'.mkQ), ts S' S k = LinearMap.trace _ _ A ∧ ∀ c (m : c ∈ S), (A ⟨_, c, m, rfl⟩).1 = S'.mkQ (c ∘ k) :=
  ⟨_, rfl, Classical.epsilon_spec (p := fun A : End ℂ_[p] (S.map S'.mkQ) => ∀ c (m : c ∈ S), (A ⟨_, c, m, rfl⟩).1 = S'.mkQ (c ∘ k))
    ⟨(S'.mapQ S' (LinearMap.funLeft _ _ k) a).restrict (by rintro _ ⟨c, m, rfl⟩; exact ⟨_, b c m, rfl⟩), fun _ _ => rfl⟩⟩
theorem ts_inf_comap_eq_ts_map (j : O → V) {S : Submodule ℂ_[p] (V → ℂ_[p])} {T' : Submodule ℂ_[p] (O → ℂ_[p])} {k : V → V} {k' : O → O} (e : k ∘ j = j ∘ k') (a : ∀ c ∈ T', c ∘ k' ∈ T') (b : ∀ c ∈ S, c ∘ k ∈ S) :
    ts (S ⊓ T'.comap (LinearMap.funLeft _ _ j)) S k = ts T' (S.map (LinearMap.funLeft _ _ j)) k' := by
  have q : ∀ c : V → ℂ_[p], (c ∘ k) ∘ j = (c ∘ j) ∘ k' := fun c => congrArg (c ∘ ·) e
  obtain ⟨A, a1, a2⟩ := exists_end_ts_eq_trace (S' := S ⊓ T'.comap (LinearMap.funLeft _ _ j)) (fun c m => ⟨b c m.1, show (c ∘ k) ∘ j ∈ T' from (q c).symm ▸ a _ m.2⟩) b
  obtain ⟨B, b1, b2⟩ := exists_end_ts_eq_trace (S := S.map (LinearMap.funLeft _ _ j)) a (by rintro _ ⟨c, m, rfl⟩; exact ⟨_, b c m, q c⟩)
  let f := LinearEquiv.ofBijective ((mapQ _ T' (LinearMap.funLeft ℂ_[p] ℂ_[p] j) (inf_le_right (a := S))).restrict (p := S.map (mkQ _)) (q := (S.map (LinearMap.funLeft _ _ j)).map T'.mkQ) (by
    rintro _ ⟨c, m, rfl⟩; exact ⟨_, ⟨c, m, rfl⟩, rfl⟩)) ⟨(injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, c, m, rfl⟩ z; exact Subtype.ext ((Quotient.mk_eq_zero _).2 ⟨m, (Quotient.mk_eq_zero T').1 (congrArg Subtype.val z)⟩)), by
      rintro ⟨_, _, ⟨c, m, rfl⟩, rfl⟩; exact ⟨⟨_, c, m, rfl⟩, rfl⟩⟩
  rw [a1, b1, ← LinearMap.trace_conj' A f]
  refine congrArg _ (LinearMap.ext (f.surjective.forall.2 ?_))
  rintro ⟨_, c, m, rfl⟩
  rw [LinearEquiv.conj_apply_apply, f.symm_apply_apply]
  exact Subtype.ext ((congrArg (mapQ _ T' _ inf_le_right) (a2 c m)).trans ((congrArg T'.mkQ (q c)).trans (b2 _ ⟨c, m, rfl⟩).symm))
variable [Group V] [TopologicalSpace V]
theorem gp_iff₂ {S : Set (Pt p V)} {Ψ} : IsGenericPointOf S Ψ ↔ Ψ ∈ S ∧ Continuous Ψ ∧ ∀ φ ∈ BoundedCharacterFunctions p V, φ Ψ = 0 → ∀ θ ∈ S, Continuous θ → φ θ = 0 := and_congr_right fun m => and_congr_right fun c =>
  ⟨fun h φ a z θ b d => by_contra fun n => h (φ · ≠ 0) ⟨φ, a, ⟨θ, b, d, n⟩, fun _ _ _ => id⟩ z, fun h _ ⟨φ, a, ⟨θ, b, d, n⟩, k⟩ => k Ψ m c fun z => n (h φ a z θ b d)⟩
theorem exists_continuous_mul_eq_one [IsTopologicalGroup V] (ψ : Pt p V) (c : Continuous ψ) : ∃ χ : Pt p V, Continuous χ ∧ ∀ y, ψ y * χ y = 1 :=
  ⟨⟨⟨fun y => ψ y⁻¹, by simp⟩, fun a b => show ψ _ = ψ _ * ψ _ by rw [mul_inv_rev, map_mul, mul_comm]⟩, c.comp continuous_inv, fun y => (ψ.map_mul _ _).symm.trans (by simp)⟩
end
set_option maxHeartbeats 400000 in
theorem uniquenessCriterion_of_stepsDeterminedByTraces (kw : StepsDeterminedByTraces) (tS : TensorAtIndependentPointsSimple) (ry : ProductStepKilledAlongDirection) (pe : RisingFamiliesPersist) : FT := by
  classical
  rintro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le oU O ab Y m S Ψ pY a2 hS gp
  obtain ⟨op, h, -⟩ := id ab
  replace kw := kw p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU
  replace tS := tS p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op
  replace ry := ry p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op U U h le_rfl
  replace pe := (((pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y).2 m pY).2 U le O ab).2
  have ke := (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O (h.trans le) op).2
  have ke' := (deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU).2
  obtain ⟨-, -, -, _, x, -, -, -, f6⟩ := (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 O O op op).1
  obtain ⟨fU, fV, -⟩ := kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 U U oU oU
  obtain ⟨_, _, _, uv⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U oU
  obtain ⟨W, w, cr⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨O, op⟩
  generalize κ.range = G at *
  obtain ⟨O₁, d, c1, H⟩ := (pY.1.2 O (h.trans le) op).1.2
  obtain ⟨O₂, d₂, c2, H'⟩ := ev_and₂ (pY.1.2 U le oU).1.2 a2
  refine ⟨O₁ ⊓ O₂ ⊓ W, max d d₂, cr_inf₂ (cr_inf₂ c1 c2) cr, ?_⟩
  rintro O' l d' ld c' _ _ rfl rfl
  have s1 := H O' (l.trans (inf_le_left.trans inf_le_left)) d' (by omega) c'
  obtain ⟨s2, t2⟩ := H' O' (l.trans (inf_le_left.trans inf_le_right)) (d' + 1) (by omega) c'
  obtain ⟨n1, -, n2⟩ := ke O' (l.trans (inf_le_right.trans w)) c'
  obtain ⟨n3, -, n4⟩ := ke' O' (l.trans (inf_le_right.trans (w.trans h))) c'
  have lK := (dr_le_self d').trans n1
  have lU := (dr_le_self d').trans n3
  rw [dr_succ] at s2 t2
  generalize dr (HomologyTrivialStabilizer p G O') d' = K at *
  have i : ⁅K, K⁆ ≤ K := K.map_subtype_commutator ▸ Subgroup.map_subtype_le _
  obtain ⟨r, e, hr⟩ := n2 K lK
  obtain ⟨r', e', hr'⟩ := n2 _ (i.trans lK)
  obtain ⟨u, eu, hu⟩ := n4 _ (i.trans lU)
  have := fU.1
  have kr := (boundedRingNoetherianFactorial_holds p _ fV).2.2.2.2.2
  obtain ⟨g1, g2, g3⟩ := gp_iff₂.1 gp
  let ι := Subgroup.inclusion h
  have q0 : Continuous ι := continuous_inclusion h
  have ql : Continuous (MonoidHom.inl U U) := continuous_id.prodMk continuous_const
  have qr : Continuous (MonoidHom.inr U U) := continuous_const.prodMk continuous_id
  have q3 : Continuous (ι.prod ι) := q0.prodMk q0
  have cc : ∀ {ψ θ : Pt p U}, Continuous ψ → Continuous θ → Continuous (ψ.coprod θ) := fun a b => (a.comp continuous_fst).mul (b.comp continuous_snd)
  have sz : ∀ θ : Pt p U, Continuous θ → ∀ φ ∈ BoundedCharacterFunctions p (U × U), φ Ψ = 0 → φ ((Ψ.comp (.inl _ _)).coprod θ) = 0 := fun θ c φ m z => g3 φ m z _ (by simpa using g1) (cc (g2.comp ql) c)
  have iy : ∀ (j : O →* U × U) (θ : Pt p U), Continuous θ → ((Ψ.comp (.inl _ _)).coprod θ).comp j = 1 → SpecialisesTrivialAlong j ((MonoidHom.inl _ _).comp ι) Ψ := fun j θ c o =>
    ⟨_, cc (g2.comp ql) c, sz θ c, o, fun φ _ z => by rwa [← MonoidHom.comp_assoc, MonoidHom.coprod_comp_inl] at z⟩
  obtain ⟨ψ', v1, v2⟩ := exists_continuous_mul_eq_one (Ψ.comp (.inl _ _)) (g2.comp ql)
  have e3 : (Ψ.comp (.inl _ _)).comp ι * (Ψ.comp (.inr _ _)).comp ι = Ψ.comp (ι.prod ι) := MonoidHom.ext fun y => (Ψ.map_mul _ _).symm.trans (congrArg Ψ (Prod.ext (mul_one _) (one_mul _)))
  have n3 : Ψ.comp (ι.prod ι) ≠ 1 := fun z => by
    obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U fU
    obtain ⟨θ, -, c, n⟩ := exists_point_of_holdsOffThinSubset (th_ne (p := p) uv.2.1)
    refine n (MonoidHom.ext fun y => ?_)
    have := O.quotient_finite_of_isOpen op
    obtain ⟨n, n0, -, hn⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
    have k : (uc p U y - 1) * ∑ i ∈ Finset.range n, uc p U y ^ i = 0 := by
      rw [mul_geom_sum, ← map_pow, sub_eq_zero]
      refine boundedFunctionRing_ext fun θ => ?_
      have := sz _ (show Continuous (ψ' * θ.1 : Pt p U) from v1.mul θ.2) _ (sub_mem (character_apply_mem_boundedFunctions (y ^ n, y ^ n)) (character_apply_mem_boundedFunctions 1)) (sub_eq_zero.2 ((DFunLike.congr_fun z ⟨_, hn⟩).trans Ψ.map_one.symm))
      rw [Pi.sub_apply, map_one, MonoidHom.coprod_apply, MonoidHom.mul_apply, ← mul_assoc, v2, one_mul, sub_eq_zero] at this
      exact this
    refine congrArg (vl ⟨θ, c⟩) (sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_right fun o => ?_))
    have := congrArg (vl ⟨1, continuous_const⟩) o
    simp only [map_sum, map_pow, show vl ⟨1, continuous_const⟩ (uc p U y) = 1 from rfl] at this
    simp [n0.ne'] at this
  have ge : ∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ R, HoldsOffThinSet R → R (Ψ.comp (.inr _ _) * ζ) := fun ζ z R ⟨φ, m, ⟨θ, _, x, n⟩, y⟩ => y _ trivial ((g2.comp qr).mul z.continuous) fun o => n (by
    obtain ⟨ζ', z1, z2⟩ := exists_continuous_mul_eq_one ζ z.continuous
    refine Eq.trans (congrArg φ (MonoidHom.ext fun y => ?_)) (sz _ (show Continuous (ζ' * θ : Pt p U) from z1.mul x) _ (kr U (MonoidHom.inr U U) (·.comp (.inr _ _) * ζ) ζ z qr (fun _ _ => rfl) φ m) o)
    beta_reduce
    rw [MonoidHom.coprod_comp_inr, MonoidHom.mul_apply, MonoidHom.mul_apply, mul_comm, ← mul_assoc, z2, one_mul])
  obtain ⟨S₂, hS₂, eS⟩ : ∃ S₂ : Set (Pt p (U × U)), (IsPrimeDivisorOfDisc S₂ ∨ S₂ = Set.univ) ∧ ∀ θ : Pt p (U × U), Continuous θ → (θ ∈ S₂ ↔ θ.comp (.inl _ _) ∈ S) := by
    rcases hS with ⟨⟨φ, m, rfl⟩, -, t, -⟩ | rfl
    · have m' := kr U (MonoidHom.inl U U) (·.comp (.inl _ _)) 1 (IsLocallyConstant.const _) ql (fun _ _ => by simp) φ m
      obtain ⟨θ, -, c, n⟩ := exists_point_of_holdsOffThinSubset t
      exact ⟨_, .inl ⟨⟨_, m', rfl⟩, ⟨Ψ, g2, g1.2⟩, ⟨_, m', ⟨θ.coprod θ, trivial, cc c c, fun z => n ⟨c, by simpa using z⟩⟩, fun _ _ _ n o => n o.2⟩, fun a x b y k =>
        (mul_eq_zero.1 (k Ψ ⟨g2, g1.2⟩)).imp (fun z θ o => g3 a x z θ ⟨o.1.comp ql, o.2⟩ o.1) fun z θ o => g3 b y z θ ⟨o.1.comp ql, o.2⟩ o.1⟩, fun θ c => and_congr_left' (iff_of_true c (c.comp ql))⟩
    · exact ⟨_, .inr rfl, fun _ _ => Iff.rfl⟩
  have fd := i1_fd (p := p) x f6
  have bz := fun (ψ : Pt p O) (c : Continuous ψ) => coboundaries_cocycles_invariant_and_le c fun k => ⟨(hr k).1, (hr k).2.2 ψ c⟩
  have d1 : Continuous ((Ψ.comp (.inl _ _)).comp ι) := (g2.comp ql).comp q0
  have d2 : Continuous ((Ψ.comp (.inr _ _)).comp ι) := (g2.comp qr).comp q0
  have d3 : Continuous (Ψ.comp (ι.prod ι)) := g2.comp q3
  have sY := (stable_iff_isGroupInvariantSubmodule e).1 (s1 _ d2)
  have fY := finiteDimensional_of_le sY.2.1
  have cf : ∀ {Z ψ n α}, Z ≤ ContinuousTwistedCocycles ψ → rCf (n := n) (ruP p r) Z α → IsSimpleCocycleCoefficientModule (fun k => r k) ψ α := fun l c => ⟨c.1, fun i j => (c.2 i j).imp fun _ o => ⟨l o.1, o.2⟩⟩
  have i2 := iy ((MonoidHom.inr _ _).comp ι) 1 continuous_const (MonoidHom.ext fun y => show Ψ (1, 1) * 1 = 1 from (mul_one _).trans Ψ.map_one)
  have i3 := iy (ι.prod ι) ψ' v1 (MonoidHom.ext fun y => v2 (ι y))
  have T2 := fun n m α β => tS K lK (fun k => r k) _ ((MonoidHom.inl _ _).comp ι) ((MonoidHom.inr _ _).comp ι) Ψ n m α β (fun k => (hr k).2.1) fV (ql.comp q0) (qr.comp q0) g2 (.inr i2)
  have T3 := fun n m α β => tS K lK (fun k => r k) _ ((MonoidHom.inl _ _).comp ι) (ι.prod ι) Ψ n m α β (fun k => (hr k).2.1) fV (ql.comp q0) q3 g2 (.inr i3)
  rw [← MonoidHom.comp_assoc] at T2 T2 T3
  have RF := @exists_sum_bilinear_translate_eq _ _ _ _ _ _ _ _ (rAn_ruP r) _ _ _ _ _ _ _ (fd _) fY (fd _) (bz _ d1).1 (bz _ d1).2.1 (bz _ d2).1 sY.2.2 (bz _ d3).1 (bz _ d3).2.1 (bz _ d1).2.2 sY.1 (bz _ d3).2.2
  replace RF := RF fun n m α β c => ⟨fun c' => (T2 n m α β (cf le_rfl c) (cf sY.2.1 c')).1, fun c' => (T3 n m α β (cf le_rfl c) (cf le_rfl c')).2⟩
  clear fd T2 T3
  obtain ⟨β, b1, b2⟩ := RF fun T' T t1 t3 sp y2 => by
    have ep : ruP p r ∘ Subgroup.inclusion i = ruP p r' := funext fun k => congrArg (LinearMap.funLeft _ _) (funext fun y => Subtype.ext (((hr _).2.1 y).trans ((hr' k).2.1 y).symm))
    have := finiteDimensional_of_le t3
    obtain ⟨A', uA, sp'⟩ := r_top (P := ruP p r') (ep ▸ fun k => sp.1 _) (ep ▸ fun k => sp.2.1 _) sp.2.2.1
    let φ : (U → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p] := LinearMap.funLeft _ _ ι
    have cm : ∀ k, u k ∘ ι = ι ∘ r' k := fun k => funext fun y => Subtype.ext (((hu k).2.1 _).trans ((hr' k).2.1 y).symm)
    have cm' : ∀ k c, φ (ruP p u k c) = ruP p r' k (φ c) := fun k c => congrArg (c ∘ ·) (cm k)
    have mp : ∀ {M}, isGroupInvariantSubmodule (ruP p u) M → isGroupInvariantSubmodule (ruP p r') (M.map φ) := fun s k => by rintro _ ⟨c, o, rfl⟩; exact ⟨_, s k c o, cm' k c⟩
    have ch : ∀ ζ : Pt p U, ζ.comp ι = 1 → ζ ∈ FiniteOrderCharacters₂ p U := fun ζ z => (IsLocallyConstant.iff_exists_open _).2 fun y => ⟨(fun t : U => y.1⁻¹ * t.1) ⁻¹' O, op.preimage (continuous_const.mul continuous_subtype_val), show _ * _ ∈ O by rw [inv_mul_cancel]; exact one_mem _, fun t o => by
      rw [← mul_inv_cancel_left y t, map_mul, show ζ (y⁻¹ * t) = 1 from DFunLike.congr_fun z ⟨_, o⟩, mul_one]⟩
    have cz : ∀ ζ : Pt p U, ζ.comp ι = 1 → Continuous (Ψ.comp (.inr _ _) * ζ : Pt p U) := fun ζ z => (g2.comp qr).mul (ch ζ z).continuous
    have su := fun ζ z => (stable_iff_isGroupInvariantSubmodule eu).1 (s2 _ (cz ζ z))
    have sB : isGroupInvariantSubmodule (ruP p r') (TwistedCoboundaries ((Ψ.comp (.inr _ _)).comp ι)) := ep ▸ fun k => (bz _ d2).1 _
    have pe := ge 1 (IsLocallyConstant.const _) _ pe
    rw [mul_one, up, iSup_subtype'] at pe
    obtain ⟨⟨ζ, z⟩, k⟩ := r_sup (rAn_ruP r') (fun ζ : {ζ : Pt p U // ζ.comp ι = 1} => (Y U (Ψ.comp (.inr _ _) * ζ.1)).map φ) (fun ζ => mp (su ζ.1 ζ.2).2.2) sB sp' (t1.trans uA) (t3.trans pe.ge)
    have ly : (Y U (Ψ.comp (.inr _ _) * ζ)).map φ ≤ _ := ((le_iSup_of_le (⟨ζ, z⟩ : {ζ : Pt p U // ζ.comp ι = 1}) le_rfl).trans le_sup_right).trans pe.le
    have fM := @finiteDimensional_of_le _ _ _ _ _ _ _ fY ly
    have zi : ∀ y, ζ (ι y) = 1 := DFunLike.congr_fun z
    have eb : φ (fun y => (Ψ.comp (.inr _ _) * ζ) y - 1) = fun y => (Ψ.comp (.inr _ _)).comp ι y - 1 := funext fun y => show _ * ζ (ι y) - 1 = _ by rw [zi, mul_one]; rfl
    obtain ⟨B', B, l1, l2, sp'', j⟩ := jordanHolder_exists_simple_annihilates_iff (rAn_ruP r') sp' sB (mp (su ζ z).2.2) (span_le.2 (by rintro _ rfl; exact ⟨_, (su ζ z).1 (subset_span rfl), eb⟩)) k
    obtain ⟨M, M1, M2, rfl, M3⟩ : ∃ M ≤ Y U (Ψ.comp (.inr _ _) * ζ), isGroupInvariantSubmodule (ruP p u) M ∧ M.map φ = B ∧ ∀ c ∈ Y U (Ψ.comp (.inr _ _) * ζ), φ c ∈ B → c ∈ M :=
      ⟨_ ⊓ B.comap φ, inf_le_left, fun k c o => ⟨(su ζ z).2.2 k c o.1, show φ _ ∈ B from cm' k c ▸ sp''.2.1 k _ o.2⟩, le_antisymm (map_le_iff_le_comap.2 inf_le_right) fun c o => (mem_map.1 (l2 o)).elim fun d t => ⟨d, ⟨t.1, show φ d ∈ B by rwa [t.2]⟩, t.2⟩, fun _ x y => ⟨x, y⟩⟩
    have b0 := l1 (subset_span eb)
    have cn := (Cn_iff_simpleSubquotient_between eu (S' := M ⊓ B'.comap φ)).2 ⟨span_le.2 (by rintro _ rfl; exact ⟨M3 _ ((su ζ z).1 (subset_span rfl)) (sp''.2.2.1.le b0), b0⟩), M1.trans (su ζ z).2.1,
      fun k c o => ⟨M2 k c o.1, show φ _ ∈ B' from cm' k c ▸ sp''.1 k _ o.2⟩, M2, inf_lt_left.2 fun o => sp''.2.2.1.not_ge (map_le_iff_le_comap.2 o), fun R s x y => y.antisymm fun c o => by
        obtain ⟨c', o', q⟩ := (sp''.2.2.2 _ (mp s) (lt_iff_le_not_ge.2 ⟨fun c o => (mem_map.1 (sp''.2.2.1.le o)).elim fun d t => ⟨d, x.le ⟨t.1, show φ d ∈ B' by rwa [t.2]⟩, t.2⟩,
          fun o => x.not_ge (le_inf y (map_le_iff_le_comap.1 o))⟩) (map_mono y)).ge ⟨c, o, rfl⟩
        simpa using add_mem o' (x.le (⟨sub_mem o (y o'), show φ _ ∈ B' by simp [q]⟩ : c - c' ∈ M ⊓ B'.comap φ))⟩
    obtain ⟨l, m, hl, hm, k⟩ := ge ζ (ch ζ z) _ t2 _ M M1 cn
    have ex : ∀ l : Q → ℂ_[p], IsZeroExtendedHom U₀ l → ∃ l', IsZeroExtendedHom U l' ∧ (∀ y : U, l' y = l y) ∧ l' ∘ (↑) ∈ ContinuousTwistedCocycles (1 : Pt p U) := fun l o => (exists_extension_of_additive_on_open oU (fun y : U => l y) (o.1.comp continuous_subtype_val) fun s t => o.2.2 _ (le s.2) _ (le t.2)).imp fun _ o =>
      ⟨o.1, o.2, mem_Zc_iff_continuous_cocycle.2 ⟨o.1.1.comp continuous_subtype_val, fun u v => by simp [o.1.2.2 _ u.2 _ v.2]⟩⟩
    obtain ⟨l', x1, x2, x3⟩ := ex l hl
    obtain ⟨m', x4, x5, x6⟩ := ex m hm
    have cζ : ζ.comp (.snd U U) ∈ FiniteOrderCharacters₂ p _ := (ch ζ z).comp_continuous continuous_snd
    have cΨ : Continuous (Ψ * ζ.comp (.snd U U) : Pt p _) := g2.mul cζ.continuous
    have il : ∀ (θ : Pt p (U × U)) (ξ : Pt p U), (θ * ξ.comp (.snd U U)).comp (.inl _ _) = θ.comp (.inl _ _) := fun θ ξ => MonoidHom.ext fun y => by simp
    obtain ⟨s, t, o, δ, dw, z'⟩ := ry _ (i.trans lK) S₂ (Ψ * ζ.comp (.snd U U)) (Ψ.comp (.inr _ _) * ζ) (Ψ.comp (ι.prod ι)) B' (M.map φ) l' m' hS₂ (gp_iff₂.2 ⟨(eS _ cΨ).2 (by rw [il]; exact g1), cΨ, fun f x y θ o c => by
        obtain ⟨ζ', z1, z2⟩ := exists_continuous_mul_eq_one ζ (ch ζ z).continuous
        refine Eq.trans (congrArg f (MonoidHom.ext fun y => ?_)) (g3 _ (kr _ id (· * ζ.comp (.snd U U)) _ cζ continuous_id (fun _ _ => rfl) f x) y (θ * ζ'.comp (.snd U U))
          (show _ ∈ S by rw [il]; exact (eS θ c).1 o) (c.mul (z1.comp continuous_snd)))
        exact ((mul_assoc _ _ _).trans (by rw [mul_comm (_ : ℂ_[p]) (ζ.comp _ y)]; exact (congrArg _ (z2 _)).trans (mul_one _))).symm⟩) (MonoidHom.ext fun _ => rfl)
      (MonoidHom.ext fun y => show Ψ (ι y, ι y) = Ψ (ι y, ι y) * ζ (ι y) by rw [zi, mul_one]) n3 ((Cn_iff_simpleSubquotient_between e').2 (by
        rw [show (Ψ.comp (.inr _ _) * ζ).comp ι = (Ψ.comp (.inr _ _)).comp ι from MonoidHom.ext fun y => show _ * ζ (ι y) = _ by rw [zi, mul_one]; rfl]
        exact ⟨l1, (l2.trans ly).trans sY.2.1, sp''⟩)) ((annihilator_subset_iff_annihilatesSubquotient e').2 fun b k => (j b).2 fun c m => uA (by
      have := y2 (b.mapDomain (Subgroup.inclusion i)) (fun g o => by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support o)
        obtain ⟨y, a, b⟩ := K.map_subtype_commutator.ge g.2
        exact (Subtype.ext b : y = Subgroup.inclusion i g) ▸ a) (fun c m => by rw [linearCombination_mapDomain, ep]; exact k c m) c m
      rwa [linearCombination_mapDomain, ep] at this)) x1 x4
    have := k s t (by
      convert ((kw _ (i.trans lU) _ _ M (cz ζ z) (ge ζ (ch ζ z) _ (th_ne uv.2.1)) cn).2 _ (add_mem (smul_mem _ s x3) (smul_mem _ t x6)) δ dw).2 (eu ▸ Set.forall_mem_range.2 fun k => by
        rw [ts_inf_comap_eq_ts_map ι (cm k) (sp''.1 k) (M2 k)]; exact z' _ (e'.ge ⟨k, rfl⟩)) using 1
      ext y; simp [x2, x5])
    exact o.elim (· this.1) (· this.2)
  refine ⟨β.mapDomain fun k => r k, ⟨e ▸ (Finset.coe_subset.2 mapDomain_support).trans (by simp), fun c m => ?_⟩, fun T x y v m c o => ?_⟩
  · rw [sum_mapDomain_index (by simp) (by simp [add_smul])]
    rw [show _ * _ = _ from e3] at m ⊢
    have := b1 c m
    rwa [r_ap] at this
  · rw [sum_mapDomain_index (by simp) (by simp [add_mul])]
    exact b2 T (fun v m => (span_le (p := LinearMap.ker T)).2 (by rintro _ rfl; exact x) m) (fun v m => (span_le (p := LinearMap.ker T.flip)).2 (by rintro _ rfl; exact y) m) v m c o
end ProPGrothendieck.VirtuallySolubleAction
