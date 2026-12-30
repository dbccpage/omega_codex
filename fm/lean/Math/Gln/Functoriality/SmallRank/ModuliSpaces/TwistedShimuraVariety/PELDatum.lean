import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Form
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
export _root_.UnitaryShimuraModels.PELDatumExistence (Set' c_fin ex_P ex_Y ex_m ex_max idm adeleIdempotent_apply conj_adeleIdempotent indicatorElement_empty idm_mem_finR adeleIdempotent_mul idm_smul_singleAdelicAlgebra mat_dual nat_inv sgl_mem_finR adeleSingle_mul_adeleIdempotent trL_eq_card_mul_trace)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]
variable (C : AdelicConjHermitianUnit k B) {ξ : k} {N : ℕ} {χ : Ad k →+ RatModInt} (H : Set' N B ξ χ)
theorem dgl_dgl_eq_self {w u : Pl k} (h : conjPlace k w = u) (h' : conjPlace k u = w) (x : LocalAlgebraAt B w) : twistedLocalAdjoint C h' (twistedLocalAdjoint C h x) = x :=
  @localDagger_localDagger k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C _ _ h h' x
theorem transport_d {w u : Pl k} (h : conjPlace k w = u) (ψ : Spl B N u) :
    ∃ ψ' : Spl B N w, ∀ x, IsIntegralMatrix₅ (ψ' x) ↔ IsIntegralMatrix₅ (ψ (twistedLocalAdjoint C h x)) :=
  @transport k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C _ _ _ h ψ
include H
theorem loc_dual {w u : Pl k} (h : conjPlace k w = u) (ψ : Spl B N w) :
    ∃ (ψ' : Spl B N u) (c : Ew k u) (g : (LocalAlgebraAt B u)ˣ), c ≠ 0 ∧
    (∀ y, (∀ x, IsIntegralMatrix₅ (ψ x) → CharacterTraceForm C ξ χ (singleAdelicAlgebra w x) (singleAdelicAlgebra u y) = 0) ↔ IsIntegralMatrix₅ (c • ψ' (y * g))) ∧
    ∀ x, (∀ y, IsIntegralMatrix₅ (c • ψ' (y * g)) → CharacterTraceForm C ξ χ (singleAdelicAlgebra w x) (singleAdelicAlgebra u y) = 0) → IsIntegralMatrix₅ (ψ x) := by
  have h' := cPl_symm h
  obtain ⟨ψ', hψ⟩ := transport_d C h' ψ
  let g : (LocalAlgebraAt B u)ˣ := Units.map (Algebra.TensorProduct.includeRight (R := k) (A := Ew k u) (B := B)).toMonoidHom C.b0
  obtain ⟨d, d0, hd⟩ := H.chi.loc u
  set η : Ew k u := algebraMap k _ ξ * N
  have η0 : η ≠ 0 := mul_ne_zero (by simpa using H.ne) (by exact_mod_cast H.pos.ne')
  have e : ∀ x y, CharacterTraceForm C ξ χ (singleAdelicAlgebra w x) (singleAdelicAlgebra u y) = χ (singleTerm₂ u (η * (ψ' (twistedLocalAdjoint C h x) * ψ' (y * g)).trace)) := fun x y => by
    rw [Ps_apply, twistedTraceForm_singleAdelicAlgebra C ξ h, pr_singleAdelicAlgebra, trL_eq_card_mul_trace ψ', mul_assoc _ _ y, map_mul ψ', Matrix.trace_mul_comm, map_mul ψ',
      map_mul ψ', Fintype.card_fin, mul_assoc, mul_assoc]
    rfl
  have i : ∀ x, IsIntegralMatrix₅ (ψ' (twistedLocalAdjoint C h x)) ↔ IsIntegralMatrix₅ (ψ x) := fun x => by
    have := hψ (twistedLocalAdjoint C h x)
    rwa [dgl_dgl_eq_self] at this
  have c0 := mul_ne_zero d0 η0
  refine ⟨ψ', d * η, g, c0, fun y => ?_, fun x hx => ?_⟩
  · rw [← mat_dual hd]
    refine ⟨fun a X hX => ?_, fun a x hx => by rw [e]; exact a _ ((i x).2 hx)⟩
    have := a (twistedLocalAdjoint C h' (ψ'.symm X)) ((i _).1 (by rwa [dgl_dgl_eq_self, ψ'.apply_symm_apply]))
    rwa [e, dgl_dgl_eq_self, ψ'.apply_symm_apply] at this
  · have := (mat_dual hd η ((d * η)⁻¹ • ψ' (twistedLocalAdjoint C h x))).1 fun Z hZ => by
      have := hx (ψ'.symm ((d * η)⁻¹ • Z) * (g⁻¹ : (LocalAlgebraAt B u)ˣ)) (by rwa [Units.inv_mul_cancel_right, ψ'.apply_symm_apply, smul_inv_smul₀ c0])
      rwa [e, Units.inv_mul_cancel_right, ψ'.apply_symm_apply, Matrix.trace_mul_comm, Matrix.smul_mul, ← Matrix.mul_smul] at this
    rwa [smul_inv_smul₀ c0, i] at this

omit H in
theorem characterTraceForm_singleAdelicAlgebra {w u : Pl k} (h : conjPlace k w = u) (x : Ad k ⊗[k] B) (y : LocalAlgebraAt B u) :
    CharacterTraceForm C ξ χ x (singleAdelicAlgebra u y) = CharacterTraceForm C ξ χ (singleAdelicAlgebra w (pr B w x)) (singleAdelicAlgebra u y) := by
  rw [Ps_apply, Ps_apply, twistedTraceForm_singleAdelicAlgebra C ξ h, twistedTraceForm_singleAdelicAlgebra C ξ h, pr_singleAdelicAlgebra]

omit H in
theorem lattice_property_holds : GlobalLatticeDatum₂ := by
  intro k _ _ _ B _ _ _ _ _ N C ξ χ H
  obtain ⟨L, Y, hY, mY, sY, ψY⟩ := ex_Y (k := k) (B := B) H.pos
  obtain ⟨P, P1, P2⟩ := ex_P (k := k)
  obtain ⟨D, D0, D1, D2⟩ := Ps_bd C H hY
  let Y' : AddSubgroup (Ad k ⊗[k] B) := ⨅ x ∈ Y, (CharacterTraceForm C ξ χ x).ker
  have mY' : ∀ y, y ∈ Y' ↔ ∀ x ∈ Y, CharacterTraceForm C ξ χ x y = 0 := fun y => by simp [Y', AddSubgroup.mem_iInf]
  have sY' : ∀ z ∈ finiteIntegralAdeles k, ∀ y ∈ Y', z • y ∈ Y' := fun z hz y hy => (mY' _).2 fun x hx => by
    rw [← C.invol z, ← Ps_smul]; exact (mY' _).1 hy _ (sY _ (c_fin H.chi C hz) _ hx)
  set Q := conjPlace k ⁻¹' P with hQ
  let F : Set (Pl k) := {w | conjPlace k w = w}
  have cQ : conjPlace k ⁻¹' Q = P := Set.ext fun w => by simp [Q, cPl_cPl]
  have cF : conjPlace k ⁻¹' F = F := Set.ext fun w => by simp only [F, Set.mem_preimage, Set.mem_ofPred_eq, cPl_cPl, eq_comm]
  have PF : P ∩ F = ∅ := Set.eq_empty_of_forall_notMem fun w ⟨a, b⟩ => (P2 w).2 (Or.inl a) b
  have QF : Q ∩ F = ∅ := Set.eq_empty_of_forall_notMem fun w ⟨a, b⟩ => (P2 w).2 (Or.inr a) b
  have nPQ : ∀ w ∈ P, w ∉ Q := fun w a b => Set.eq_empty_iff_forall_notMem.1 P1 w ⟨a, b⟩
  have sum : idm P + idm Q + idm F = 1 := FiniteAdeleRing.ext _ fun w => by
    rw [ad_add, ad_add, adeleIdempotent_apply, adeleIdempotent_apply, adeleIdempotent_apply, show (1 : Ad k) w = 1 from rfl]
    by_cases a : w ∈ P
    · simp [a, nPQ w a, show w ∉ F from (P2 w).2 (Or.inl a)]
    · by_cases b : w ∈ Q
      · simp [a, b, show w ∉ F from (P2 w).2 (Or.inr b)]
      · have : w ∈ F := by_contra fun c => ((P2 w).1 c).elim a b
        simp [a, b, this]
  have dec : ∀ v : Ad k ⊗[k] B, v = idm P • v + idm Q • v + idm F • v := fun v => by
    rw [← add_smul, ← add_smul, sum, one_smul]
  have sq : ∀ (S : Set (Pl k)) (v v' : Ad k ⊗[k] B), CharacterTraceForm C ξ χ (idm S • v) v' =
      CharacterTraceForm C ξ χ (idm S • v) (idm (conjPlace k ⁻¹' S) • v') := fun S v v' => by
    rw [← conj_adeleIdempotent C, ← Ps_smul, smul_smul, adeleIdempotent_mul, Set.inter_self]
  let ml : Ad k → Ad k ⊗[k] B →+ Ad k ⊗[k] B := fun a => DistribSMul.toAddMonoidHom _ a
  let X : AddSubgroup (Ad k ⊗[k] B) := Y.comap (ml (idm P)) ⊓ Y'.comap (ml (idm Q)) ⊓ (Y ⊓ Y').comap (ml (idm F))
  have mX : ∀ v, v ∈ X ↔ (idm P • v ∈ Y ∧ idm Q • v ∈ Y') ∧ idm F • v ∈ Y ∧ idm F • v ∈ Y' := fun v => Iff.rfl
  obtain ⟨Λ, hX, hΛ⟩ := ex_max (CharacterTraceForm C ξ χ) (Ps_alt C H) (Ps_skew C H) X fun v hv v' hv' => by
    rw [mX] at hv hv'
    rw [dec v, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, sq P, sq Q, sq F, cQ, cF,
      (mY' _).1 hv'.1.2 _ hv.1.1, (mY' _).1 hv'.2.2 _ hv.2.1, Ps_skew C H, (mY' _).1 hv.1.2 _ hv'.1.1]
    simp
  have iP : ∀ v, idm P • v ∈ Y → idm P • v ∈ Λ := fun v hv => hX ((mX _).2 (by
    simp only [smul_smul, adeleIdempotent_mul, Set.inter_self, Set.inter_comm Q P, Set.inter_comm F P, P1, PF, indicatorElement_empty, zero_smul,
      zero_mem, hv, and_self]))
  have iQ : ∀ v, idm Q • v ∈ Y' → idm Q • v ∈ Λ := fun v hv => hX ((mX _).2 (by
    simp only [smul_smul, adeleIdempotent_mul, Set.inter_self, Set.inter_comm F Q, P1, QF, indicatorElement_empty, zero_smul,
      zero_mem, hv, and_self]))
  have i0 : ∀ v ∈ Y, v ∈ Y' → v ∈ Λ := fun v a b => hX ((mX _).2
    ⟨⟨sY _ (idm_mem_finR _) _ a, sY' _ (idm_mem_finR _) _ b⟩, sY _ (idm_mem_finR _) _ a, sY' _ (idm_mem_finR _) _ b⟩)
  have oQ : ∀ v ∈ Λ, idm Q • v ∈ Y' := fun v hv => (mY' _).2 fun x hx => by
    rw [← conj_adeleIdempotent C, ← Ps_smul]; exact (hΛ _).1 (iP x (sY _ (idm_mem_finR _) _ hx)) _ hv
  have sQ : ∀ z ∈ finiteIntegralAdeles k, ∀ v ∈ Λ, (z * idm Q) • v ∈ Λ := fun z hz v hv => by
    have := sY' z hz _ (oQ v hv)
    rw [smul_comm] at this
    rw [mul_comm, mul_smul]; exact iQ _ this
  have sP : ∀ z ∈ finiteIntegralAdeles k, ∀ v ∈ Λ, (z * idm P) • v ∈ Λ := fun z hz v hv => (hΛ _).2 fun v' hv' => by
    rw [Ps_smul, map_mul, conj_adeleIdempotent]; exact (hΛ _).1 hv _ (sQ _ (c_fin H.chi C hz) _ hv')
  have DY' : ∀ y ∈ Y, D • y ∈ Y' := fun y hy => (mY' _).2 fun x hx => D1 x hx y hy
  have DY : ∀ y ∈ Y, D • y ∈ Λ := fun y hy => i0 _ (nsmul_mem hy _) (DY' y hy)
  have DL : ∀ v ∈ Λ, D • D • v ∈ Y := fun v hv => D2 _ fun x hx => by
    rw [map_nsmul, ← AddMonoidHom.nsmul_apply, ← map_nsmul]; exact (hΛ _).1 (DY x hx) _ hv
  refine ⟨Λ, hY.of_cmp (Nat.mul_pos D0 D0) (fun y hy => ?_) fun y hy => ?_, hΛ, fun w hw z hz y hy => ?_,
    fun w hw hs => ?_, ?_⟩
  · rw [mul_smul]; exact nsmul_mem (DY y hy) _
  · rw [mul_smul]; exact DL y hy
  · rcases (P2 w).1 hw with a | a
    · rw [← adeleSingle_mul_adeleIdempotent a]; exact sP _ (sgl_mem_finR hz) _ hy
    · rw [← adeleSingle_mul_adeleIdempotent (S := Q) a]; exact sQ _ (sgl_mem_finR hz) _ hy
  · have key : ∀ w ∈ P, ∀ u, conjPlace k w = u → Nonempty (Spl B N w) → ∃ (ψ : Spl B N w) (ψ' : Spl B N u) (c : Ew k u)
        (g : (LocalAlgebraAt B u)ˣ), c ≠ 0 ∧ (∀ y, singleAdelicAlgebra w y ∈ Λ ↔ IsIntegralMatrix₅ (ψ y)) ∧ ∀ y, singleAdelicAlgebra u y ∈ Λ ↔ IsIntegralMatrix₅ (c • ψ' (y * g)) := fun w a u h hs => by
      obtain ⟨ψ, hψ⟩ := ψY w hs
      obtain ⟨ψ', c, g, c0, l1, l2⟩ := loc_dual C H h ψ
      have uQ : u ∈ Q := by change conjPlace k u ∈ P; rwa [cPl_symm h]
      have sw : ∀ x, IsIntegralMatrix₅ (ψ x) → singleAdelicAlgebra w x ∈ Y := fun x hx => (mY _).2 fun v => by
        by_cases e : v = w
        · subst e; rw [pr_singleAdelicAlgebra]; exact (hψ x).2 hx
        · rw [pr_singleAdelicAlgebra_ne e]; exact zero_mem _
      have k1 : ∀ x, IsIntegralMatrix₅ (ψ x) → singleAdelicAlgebra w x ∈ Λ := fun x hx => by
        have := iP (singleAdelicAlgebra w x)
        rw [idm_smul_singleAdelicAlgebra, if_pos a] at this
        exact this (sw x hx)
      have k2 : ∀ y, IsIntegralMatrix₅ (c • ψ' (y * g)) → singleAdelicAlgebra u y ∈ Λ := fun y hy => by
        have := iQ (singleAdelicAlgebra u y)
        rw [idm_smul_singleAdelicAlgebra, if_pos uQ] at this
        refine this ((mY' _).2 fun x hx => ?_)
        rw [characterTraceForm_singleAdelicAlgebra C h]; exact (l1 y).2 hy _ ((hψ _).1 ((mY _).1 hx w))
      exact ⟨ψ, ψ', c, g, c0, fun x => ⟨fun hx => l2 x fun y hy => (hΛ _).1 hx _ (k2 y hy), k1 x⟩,
        fun y => ⟨fun hy => (l1 y).1 fun x hx => (hΛ _).1 (k1 x hx) _ hy, k2 y⟩⟩
    rcases (P2 w).1 hw with a | a
    · obtain ⟨ψ, -, -, -, -, h1, -⟩ := key w a _ rfl hs
      exact ⟨ψ, 1, 1, one_ne_zero, by simpa using h1⟩
    · obtain ⟨-, ψ', c, g, c0, -, h1⟩ := key _ a w (cPl_cPl w) ⟨(transport_d C (cPl_cPl w) hs.some).choose⟩
      exact ⟨ψ', c, g, c0, h1⟩
  · have D3 : 0 < D * (D * D) := by positivity
    obtain ⟨m, m0, m1, m2⟩ := ex_m F _ D3
    refine ⟨m, m0, m1, fun z hz y hy => ?_⟩
    rw [dec y, smul_add, smul_add, smul_add, smul_add, smul_smul z, smul_smul z, smul_smul z]
    refine add_mem (nsmul_mem (add_mem (sP z hz y hy) (sQ z hz y hy)) m |> fun h => by rwa [smul_add] at h) ?_
    let z' : Ad k := (m : Ad k) * algebraMap k (Ad k) ((D * (D * D) : ℕ) : k)⁻¹ * idm F
    have hz' : z' ∈ finiteIntegralAdeles k := fun w => by
      simp only [z', ad_mul, adeleIdempotent_apply]
      split_ifs with a
      · have n0 : Valued.v ((D * (D * D) : ℕ) : Ew k w) ≠ 0 := by
          rw [Valuation.ne_zero_iff]; exact_mod_cast D3.ne'
        rw [mul_one, ← ev_apply, ← ev_apply, map_natCast, AlgHom.commutes, map_inv₀, map_natCast, map_mul, map_inv₀,
          mul_inv_le_iff₀ (zero_lt_iff.2 n0), one_mul]
        exact m2 w a
      · simp
    have : m • (z * idm F) • y = D • (z * z') • D • D • y := by
      simp only [← Nat.cast_smul_eq_nsmul (Ad k), smul_smul]
      congr 1
      have := nat_inv (k := k) D3
      push_cast at this
      simp only [z']; push_cast
      linear_combination (-(m : Ad k) * z * idm F) * this
    rw [this]
    exact DY _ (sY _ (mul_mem hz hz') _ (DL y hy))
end TwistedShimuraGeometry.PELDatumTransport

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
export _root_.UnitaryShimuraModels.PELDatumExistence (omP_holds Set' xiP_holds ex_chi nat_mem)
end TwistedShimuraGeometry.PELDatumTransport
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding PELDatumProperty DivisionPlaceProperty GFullP PELLatticeProperty LocalDatumProperty CharacterTraceForm₂ Ps_alt Ps_apply Ps_bd characterTraceForm_singleAdelicAlgebra₂ Ps_skew Ps_smul Sat Stab TwistedAdelicTraceForm twistedAdelicTraceForm_mul_tmul_star continuous_twistedAdelicTraceForm twistedAdelicTraceForm_mul_left twistedAdelicTraceForm_smul_left twistedAdelicTraceForm_smul_right twistedAdelicTraceForm_singleAdelicAlgebra pelLatticeProperty_holds loc_dual
theorem algebraDatumExists_of_parts (hD : DatP) (hV : DivisionPlaceDatum) (hL : LocalLatticeDatum) : AlgebraDatumExists := by
  intro k E₀ _ _ B _ _ _ _ _ N C S φ₀ hb hN hd
  obtain ⟨two, ω, t, n, ot, mem, tr, nm, ne, dis⟩ := omP_holds k E₀ hb
  obtain ⟨χ, hχ⟩ := ex_chi (k := k)
  have ne' : star (ω : k) ≠ ω := fun e => ne (by
    rw [e] at tr
    apply RingOfIntegers.coe_injective
    change (ω : k) = algebraMap (𝓞 k) k (t - ω)
    rw [map_sub, map_intCast, ← tr]; exact (add_sub_cancel_right _ _).symm)
  obtain ⟨ξ, x1, x2, x3⟩ := xiP_holds k (φ₀.comp (algebraMap k Qb)) ω ne'
  have H : Set' N B ξ χ := ⟨hd.central, by omega, hd.dim, x1, x2, hχ⟩
  obtain ⟨Λ, co, sd, st, lc, m, m0, m1, m2⟩ := lattice_property_holds k B N C ξ χ H
  have ns : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → (m : 𝓞 k) ∉ w.asIdeal := fun w hw h => by
    obtain ⟨p, hp, pm, pw⟩ := nat_mem w m m0 h
    obtain ⟨u, hu, pu⟩ := m1 p hp pm
    have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hb hw hp pw pu
    rw [hu] at this; tauto
  have om : Odd m := Nat.not_even_iff_odd.1 fun e => by
    obtain ⟨u, hu, pu⟩ := m1 2 Nat.prime_two e.two_dvd
    exact UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne (two u (by simpa using pu)) hu
  have mk : (m : k) ≠ 0 := by exact_mod_cast m0.ne'
  have cs : (((m : 𝓞 k) * ω : 𝓞 k) : k) = m * (ω : k) := by simp
  have fac : (m : 𝓞 k) * ω - (((m * t : ℤ) : 𝓞 k) - m * ω) = m * (ω - (t - ω)) := by push_cast; ring
  obtain ⟨D, b, e, sat, hΛ⟩ := hD k E₀ B N C φ₀ ξ χ Λ (m * ω) (m * t) (m * m * n) H co sd
    (om.natCast.mul ot) (by
      rw [cs]; push_cast; exact mul_mem (natCast_mem _ _) mem)
    (by rw [cs, star_mul', star_natCast, ← mul_add, tr]; simp)
    (by rw [cs, star_mul', star_natCast, mul_mul_mul_comm, nm]; simp)
    (fun h => by
      rw [← sub_eq_zero, fac, mul_eq_zero, sub_eq_zero] at h
      exact h.elim (by exact_mod_cast m0.ne') ne)
    (fun w hw h => by
      rw [fac] at h
      exact (w.isPrime.mem_or_mem h).elim (ns w hw) (dis w hw))
    (fun y hy => by
      have := m2 _ ((algebraMap_mem_finiteIntegralAdeles_iff (ω : k)).2 ω.2) y hy
      rwa [algebraMap_smul, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← cs] at this)
    (fun φ h h' => x3 φ (by
      replace h : φ (((m : 𝓞 k) * ω : 𝓞 k) : k) = (φ₀.comp (algebraMap k Qb)) (((m : 𝓞 k) * ω : 𝓞 k) : k) := h
      rw [cs, map_mul, map_mul, map_natCast, map_natCast] at h
      exact mul_left_cancel₀ (by exact_mod_cast m0.ne') h) h')
  subst e
  have stab : ∀ w, conjPlace k w ≠ w → Stab b w := fun w hw z hz y hy =>
    (hΛ _).2 (st w hw z hz _ ((hΛ _).1 (by simpa using hy)))
  refine ⟨D, b, rfl, fun w hw hs => ?_, fun s hs => hV k E₀ B C φ₀ D b s sat (stab s (hd.spl s hs).1) (hd.div s hs)⟩
  obtain ⟨ψ, c, g, c0, h⟩ := lc w (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hw) hs
  obtain ⟨l, hl⟩ := hL k E₀ B C φ₀ D b w ψ c g hb sat (fun u hu => stab u (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hu)) hw c0
    fun y => (hΛ _).trans (h y)
  exact ⟨l, ψ, hl⟩
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (bcMap_comp bcMap_congr bcMap_id bcMap_snd finiteEtale_baseChangeMap smoothProjective_baseChange)

section
variable {R A : Type} [CommRing R] [CommRing A] {X Y : SmallScheme₃} {f : X ⟶ Sp R} {f' : Y ⟶ Sp R} {φ : R →+* A}









end





section tower
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} (T : Tower C I)

abbrev GeometricLevelFibre (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) : SmallScheme₃ := bc (T.f K) (algebraMap k Qb)
abbrev yK (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) : GeometricLevelFibre T K ⟶ Sp Qb := pullback.snd _ _
def Adm (g : TwistedUnitarySimilitudeGroup B C) (K' K : Subgroup (TwistedUnitarySimilitudeGroup B C)) : Prop := T.sm K' ∧ T.sm K ∧ ∀ a ∈ K', g⁻¹ * a * g ∈ K
def tK (g : TwistedUnitarySimilitudeGroup B C) (K' K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (h : Adm T g K' K) : GeometricLevelFibre T K' ⟶ GeometricLevelFibre T K :=
  bcMap _ (T.t g K' K h.1 h.2.1 h.2.2) (T.t_over g K' K h.1 h.2.1 h.2.2)

variable {T}
theorem transition_comp_structureMap {g K' K} (h : Adm T g K' K) : tK T g K' K h ≫ yK T K = yK T K' := bcMap_snd _ _
theorem finiteEtale_transition {g K' K} (h : Adm T g K' K) : IsFiniteEtale (tK T g K' K h) :=
  finiteEtale_baseChangeMap _ _ (T.transition_finiteEtale₂ g K' K h.1 h.2.1 h.2.2)
theorem transition_comp₂ {g h K'' K' K} (h₁ : Adm T g K'' K') (h₂ : Adm T h K' K) (h₃ : Adm T (g * h) K'' K) :
    tK T g K'' K' h₁ ≫ tK T h K' K h₂ = tK T (g * h) K'' K h₃ := by
  unfold tK
  rw [bcMap_comp (h'' := by rw [Category.assoc, T.t_over, T.t_over])]
  exact bcMap_congr (T.t_comp g h K'' K' K h₁.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 h₃.2.2) _ _
theorem transition_eq_id_of_mem {g K} (hK : T.sm K) (hg : g ∈ K) (h : Adm T g K K) : tK T g K K h = 𝟙 _ := by
  unfold tK; rw [bcMap_congr (T.t_mem g K hK h.2.2 hg) _ (by simp), bcMap_id]
theorem smoothProper_structureMap {K} (hK : T.sm K) : SP (N - 1) (yK T K) := smoothProjective_baseChange _ (T.sp K hK)

theorem adm_one {K' K} (h' : T.sm K') (h : T.sm K) (hle : K' ≤ K) : Adm T 1 K' K :=
  ⟨h', h, fun a ha => by simpa using hle ha⟩
theorem adm_mem {g K} (h : T.sm K) (hg : g ∈ K) : Adm T g K K :=
  ⟨h, h, fun a ha => K.mul_mem (K.mul_mem (K.inv_mem hg) ha) hg⟩
theorem adm_conj {g K} (h : T.sm K) : Adm T g (K.map (MulAut.conj g).toMonoidHom) K := by
  refine ⟨T.sm_conj K g h, h, fun _ ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.1 ha
  simpa [mul_assoc] using hb
end tower
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (eq_sec ptOf sec sec_inj sec_map sec_snd)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} (T : Tower C I)

def levelSection (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (p : T.Pt) : Sp Qb ⟶ GeometricLevelFibre T K := sec (T.pt K p)
variable {T}
@[simp] theorem levelSection_comp_structureMap (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (p : T.Pt) : levelSection T K p ≫ yK T K = 𝟙 _ := sec_snd _
theorem levelSection_comp_transition {g K' K} (h : Adm T g K' K) (p : T.Pt) :
    levelSection T K' p ≫ tK T g K' K h = levelSection T K (T.act p g) := by
  unfold levelSection tK; rw [sec_map]; congr 1; exact Subtype.ext (T.pt_t g K' K h.1 h.2.1 h.2.2 p)
theorem levelSection_surjective {K} (hK : T.sm K) (s : Sp Qb ⟶ GeometricLevelFibre T K) (hs : s ≫ yK T K = 𝟙 _) : ∃ p, s = levelSection T K p := by
  obtain ⟨p, hp⟩ := T.pt_surj K hK (ptOf s hs)
  exact ⟨p, by rw [eq_sec s hs, ← hp]; rfl⟩
theorem levelSection_eq_iff {K} (hK : T.sm K) (p p' : T.Pt) : levelSection T K p = levelSection T K p' ↔ ∃ a ∈ K, p' = T.act p a := by
  rw [← T.pt_eq K p p' hK]; exact ⟨fun h => sec_inj h, fun h => by rw [levelSection, levelSection, h]⟩
theorem act_inj {K} (hK : T.sm K) {p : T.Pt} {x y : TwistedUnitarySimilitudeGroup B C} (h : T.act p x = T.act p y) (hxy : x⁻¹ * y ∈ K) :
    x = y := by
  have e : T.act (T.act p x) (x⁻¹ * y) = T.act p x := by rw [← T.act_mul, mul_inv_cancel_left, h]
  exact inv_mul_eq_one.1 (T.pt_free K _ _ hK hxy e)
theorem levelSection_act_of_mem {K} (hK : T.sm K) (p : T.Pt) {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) : levelSection T K (T.act p a) = levelSection T K p :=
  ((levelSection_eq_iff hK _ _).2 ⟨a, ha, rfl⟩).symm

theorem card_fibre {K K₂ : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : T.sm K) (h2 : T.sm K₂) (hle : K₂ ≤ K)
    (p : Sp Qb ⟶ GeometricLevelFibre T K) (hp : p ≫ yK T K = 𝟙 _) :
    Nat.card {x : Sp Qb ⟶ GeometricLevelFibre T K₂ // x ≫ tK T 1 K₂ K (adm_one h2 hK hle) = p} =
      Nat.card (K ⧸ K₂.subgroupOf K) := by
  obtain ⟨P, rfl⟩ := levelSection_surjective hK p hp
  let F : K ⧸ K₂.subgroupOf K → {x : Sp Qb ⟶ GeometricLevelFibre T K₂ // x ≫ tK T 1 K₂ K (adm_one h2 hK hle) = levelSection T K P} :=
    Quotient.lift (fun a : K => ⟨levelSection T K₂ (T.act P a), by
      rw [levelSection_comp_transition, T.act_one, levelSection_act_of_mem hK _ a.2]⟩) (by
      intro a b hab
      have hab' : (a : TwistedUnitarySimilitudeGroup B C)⁻¹ * b ∈ K₂ := by
        have := (QuotientGroup.leftRel_apply).1 hab; simpa [Subgroup.mem_subgroupOf] using this
      apply Subtype.ext
      show levelSection T K₂ (T.act P a) = levelSection T K₂ (T.act P b)
      rw [show (b : TwistedUnitarySimilitudeGroup B C) = a * ((a : TwistedUnitarySimilitudeGroup B C)⁻¹ * b) by group, T.act_mul, levelSection_act_of_mem h2 _ hab'])
  have hinj : Function.Injective F := by
    intro q q'
    induction q using Quotient.inductionOn with | h a => ?_
    induction q' using Quotient.inductionOn with | h b => ?_
    intro e
    have e' : levelSection T K₂ (T.act P a) = levelSection T K₂ (T.act P b) := congrArg Subtype.val e
    obtain ⟨c, hc, hcb⟩ := (levelSection_eq_iff h2 _ _).1 e'
    rw [← T.act_mul] at hcb
    have hbc : (b : TwistedUnitarySimilitudeGroup B C) = a * c := act_inj hK hcb (by
      have := K.mul_mem (K.inv_mem b.2) (K.mul_mem a.2 (hle hc)); simpa [mul_assoc] using this)
    apply Quotient.sound
    apply (QuotientGroup.leftRel_apply).2
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hbc]
    simpa using hc
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    have hxs : x ≫ yK T K₂ = 𝟙 _ := by rw [← transition_comp_structureMap (adm_one h2 hK hle), ← Category.assoc, hx, levelSection_comp_structureMap]
    obtain ⟨Q, rfl⟩ := levelSection_surjective h2 x hxs
    rw [levelSection_comp_transition, T.act_one] at hx
    obtain ⟨a, ha, rfl⟩ := (levelSection_eq_iff hK _ _).1 hx.symm
    exact ⟨Quotient.mk _ ⟨a, ha⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)).symm
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}

theorem transition_congr {g g' K' K} (e : g = g') (h : Adm T g K' K) (h' : Adm T g' K' K) :
    tK T g K' K h = tK T g' K' K h' := by subst e; rfl
theorem transition_comp_of_mul_eq {g h g'' K'' K' K} (h₁ : Adm T g K'' K') (h₂ : Adm T h K' K) (h₃ : Adm T g'' K'' K)
    (e : g * h = g'') : tK T g K'' K' h₁ ≫ tK T h K' K h₂ = tK T g'' K'' K h₃ := by
  subst e; exact transition_comp₂ h₁ h₂ h₃
theorem adm_mul {g h K'' K' K} (h₁ : Adm T g K'' K') (h₂ : Adm T h K' K) : Adm T (g * h) K'' K :=
  ⟨h₁.1, h₂.2.1, fun a ha => by
    have := h₂.2.2 _ (h₁.2.2 a ha); simpa [mul_assoc] using this⟩
theorem adm_of_eq {g g' K' K} (e : g = g') (h : Adm T g K' K) : Adm T g' K' K := e ▸ h
theorem adm_le {g K₁ K₂ K} (h : Adm T g K₁ K) (h₂ : T.sm K₂) (hle : K₂ ≤ K₁) : Adm T g K₂ K :=
  ⟨h₂, h.2.1, fun a ha => h.2.2 a (hle ha)⟩

variable (T) in
structure TwistedSmallLevel where
  K : Subgroup (TwistedUnitarySimilitudeGroup B C)
  sm : T.sm K
instance instPreorderLv : Preorder (TwistedSmallLevel T) where
  le a b := b.K ≤ a.K
  le_refl a := le_refl a.K
  le_trans _ _ _ h h' := le_trans h' h
instance instIsDirectedOrderLv : IsDirectedOrder (TwistedSmallLevel T) := ⟨fun a b => by
  obtain ⟨K', hK', hs, -⟩ := T.small_cofinal a.K b.K a.sm (T.small_isOpen_isCompact b.K b.sm).1
  exact ⟨⟨K', hs⟩, fun x hx => (hK' hx).1, fun x hx => (hK' hx).2⟩⟩

variable {l : ℕ} [Fact l.Prime] (W : Coh l) (i : ℕ)
variable (T) in
abbrev LevelCohomology₂ (K : TwistedSmallLevel T) : Type := W.H (GeometricLevelFibre T K.K) i
variable (T) in
def fT (K₁ K₂ : TwistedSmallLevel T) (h : K₁ ≤ K₂) : LevelCohomology₂ T W i K₁ →ₗ[ℚ_[l]] LevelCohomology₂ T W i K₂ :=
  W.pull (tK T 1 K₂.1 K₁.K (adm_one K₂.sm K₁.sm h)) i
variable (T) in
abbrev TowerCohomologyLimit : Type := Module.DirectLimit (LevelCohomology₂ T W i) (fT T W i)
variable (T) in
def ofK (K : TwistedSmallLevel T) : LevelCohomology₂ T W i K →ₗ[ℚ_[l]] TowerCohomologyLimit T W i := Module.DirectLimit.of ℚ_[l] (TwistedSmallLevel T) _ _ K

variable {W i}
theorem cohomology_directedSystem (hW : WeilCoh W) : DirectedSystem (LevelCohomology₂ T W i) (fun a b h => fT T W i a b h) where
  map_self a x := by
    simp only [fT]; rw [transition_eq_id_of_mem a.sm (one_mem _) _, hW.pull_id]; rfl
  map_map a b c hab hbc x := by
    simp only [fT]; rw [← LinearMap.comp_apply, ← hW.pull_comp, transition_comp_of_mul_eq _ _ _ (mul_one 1)]

theorem ofLevel_transitionMap (K₁ K₂ : TwistedSmallLevel T) (h : K₁ ≤ K₂) (x : LevelCohomology₂ T W i K₁) : ofK T W i K₂ (fT T W i K₁ K₂ h x) = ofK T W i K₁ x :=
  Module.DirectLimit.of_f

theorem ofLevel_pull_transition (hW : WeilCoh W) {g : TwistedUnitarySimilitudeGroup B C} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (K₁ K₂ : TwistedSmallLevel T) (h12 : K₁ ≤ K₂)
    (h₁ : Adm T g K₁.K K) (h₂ : Adm T g K₂.K K) (v : W.H (GeometricLevelFibre T K) i) :
    ofK T W i K₂ (W.pull (tK T g K₂.K K h₂) i v) = ofK T W i K₁ (W.pull (tK T g K₁.K K h₁) i v) := by
  rw [← ofLevel_transitionMap K₁ K₂ h12]; congr 1
  simp only [fT]; rw [← LinearMap.comp_apply, ← hW.pull_comp, transition_comp_of_mul_eq _ _ _ (one_mul g)]

theorem ofLevel_pull_transition_eq (hW : WeilCoh W) {g : TwistedUnitarySimilitudeGroup B C} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (K₁ K₂ : TwistedSmallLevel T)
    (h₁ : Adm T g K₁.K K) (h₂ : Adm T g K₂.K K) (v : W.H (GeometricLevelFibre T K) i) :
    ofK T W i K₂ (W.pull (tK T g K₂.K K h₂) i v) = ofK T W i K₁ (W.pull (tK T g K₁.K K h₁) i v) := by
  obtain ⟨K₃, h13, h23⟩ := exists_ge_ge K₁ K₂
  rw [← ofLevel_pull_transition hW K₂ K₃ h23 h₂ (adm_le h₂ K₃.sm h23), ofLevel_pull_transition hW K₁ K₃ h13 h₁ (adm_le h₂ K₃.sm h23)]

def cjL (g : TwistedUnitarySimilitudeGroup B C) (K : TwistedSmallLevel T) : TwistedSmallLevel T := ⟨K.K.map (MulAut.conj g).toMonoidHom, T.sm_conj K.K g K.sm⟩
theorem admissible_conjLevel (g : TwistedUnitarySimilitudeGroup B C) (K : TwistedSmallLevel T) : Adm T g (cjL g K).K K.K := adm_conj K.sm

def TowerRightTranslation (hW : WeilCoh W) (g : TwistedUnitarySimilitudeGroup B C) : Module.End ℚ_[l] (TowerCohomologyLimit T W i) :=
  Module.DirectLimit.lift ℚ_[l] (TwistedSmallLevel T) _ _
    (fun K => ofK T W i (cjL g K) ∘ₗ W.pull (tK T g (cjL g K).K K.K (admissible_conjLevel g K)) i) (by
      intro K₁ K₂ h x
      simp only [LinearMap.comp_apply, fT]
      rw [← LinearMap.comp_apply (W.pull _ i), ← hW.pull_comp, transition_comp_of_mul_eq (admissible_conjLevel g K₂)
        (adm_one K₂.sm K₁.sm h) (adm_of_eq (mul_one g) (adm_mul (admissible_conjLevel g K₂) (adm_one K₂.sm K₁.sm h))) (mul_one g)]
      exact ofLevel_pull_transition_eq hW _ _ _ _ x)

theorem towerRightTranslation_ofLevel (hW : WeilCoh W) (g : TwistedUnitarySimilitudeGroup B C) (K K' : TwistedSmallLevel T) (h : Adm T g K'.K K.K) (v : LevelCohomology₂ T W i K) :
    TowerRightTranslation hW g (ofK T W i K v) = ofK T W i K' (W.pull (tK T g K'.K K.K h) i v) := by
  unfold TowerRightTranslation
  refine (Module.DirectLimit.lift_of (R := ℚ_[l]) (ι := TwistedSmallLevel T) (G := LevelCohomology₂ T W i) (f := fT T W i) _ _ v).trans ?_
  exact ofLevel_pull_transition_eq hW _ _ _ _ v

theorem exists_eq_ofLevel (K₀ : TwistedSmallLevel T) (x : TowerCohomologyLimit T W i) : ∃ K v, x = ofK T W i K v := by
  have : Nonempty (TwistedSmallLevel T) := ⟨K₀⟩
  obtain ⟨K, v, h⟩ := Module.DirectLimit.exists_of x
  exact ⟨K, v, h.symm⟩

def RR (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) : TwistedUnitarySimilitudeGroup B C →* Module.End ℚ_[l] (TowerCohomologyLimit T W i) where
  toFun g := TowerRightTranslation hW g
  map_one' := by
    apply LinearMap.ext; intro x
    obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel K₀ x
    rw [towerRightTranslation_ofLevel hW 1 K K (adm_mem K.sm (one_mem _)), transition_eq_id_of_mem K.sm (one_mem _), hW.pull_id]; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro x
    obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel K₀ x
    have h₁ := admissible_conjLevel h K
    have h₂ := admissible_conjLevel g (cjL h K)
    rw [Module.End.mul_apply, towerRightTranslation_ofLevel hW h K (cjL h K) h₁, towerRightTranslation_ofLevel hW g (cjL h K) (cjL g (cjL h K)) h₂,
      towerRightTranslation_ofLevel hW (g * h) K (cjL g (cjL h K)) (adm_mul h₂ h₁), ← LinearMap.comp_apply (W.pull _ i),
      ← hW.pull_comp, transition_comp₂ h₂ h₁ (adm_mul h₂ h₁)]

theorem towerRep_ofLevel (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (g : TwistedUnitarySimilitudeGroup B C) (K K' : TwistedSmallLevel T) (h : Adm T g K'.K K.K)
    (v : LevelCohomology₂ T W i K) : RR hW K₀ g (ofK T W i K v) = ofK T W i K' (W.pull (tK T g K'.K K.K h) i v) :=
  towerRightTranslation_ofLevel hW g K K' h v
end TwistedShimuraCohomology.TowerCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}

theorem isTopologicalGroup_unitarySimilitude : IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C) := by
  have : IsModuleTopology (Ad k) (Ad k ⊗[k] B) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing (Ad k) (Ad k ⊗[k] B)
  infer_instance

theorem finIdx {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : T.sm K) {H : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hH : IsOpen (H : Set (TwistedUnitarySimilitudeGroup B C))) :
    Finite (K ⧸ H.subgroupOf K) := by
  have := isTopologicalGroup_unitarySimilitude (B := B) (C := C)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (T.small_isOpen_isCompact K hK).2
  apply Subgroup.quotient_finite_of_isOpen
  rw [Subgroup.coe_subgroupOf]
  exact hH.preimage continuous_subtype_val

omit [FiniteDimensional k B] in
theorem mem_map_conj_iff {g a : TwistedUnitarySimilitudeGroup B C} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} :
    a ∈ K.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * a * g ∈ K := by
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa [mul_assoc] using hb
  · intro h; exact ⟨_, h, by simp [mul_assoc]⟩

def Sg (g : TwistedUnitarySimilitudeGroup B C) (K' K : Subgroup (TwistedUnitarySimilitudeGroup B C)) : Set (TwistedUnitarySimilitudeGroup B C ⧸ K') := {q | q.out * g ∈ K}

theorem finite_cosets_of_admissible {g : TwistedUnitarySimilitudeGroup B C} {K' K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (h : Adm T g K' K) : (Sg g K' K).Finite := by
  have hH : IsOpen ((K'.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup (TwistedUnitarySimilitudeGroup B C)) : Set (TwistedUnitarySimilitudeGroup B C)) :=
    (T.small_isOpen_isCompact _ (T.sm_conj K' g⁻¹ h.1)).1
  have := finIdx h.2.1 hH
  let F : Sg g K' K → K ⧸ (K'.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K :=
    fun q => QuotientGroup.mk ⟨q.1.out * g, q.2⟩
  refine Set.finite_coe_iff.1 (Finite.of_injective F ?_)
  intro q₁ q₂ e
  have e' := QuotientGroup.eq.1 e
  rw [Subgroup.mem_subgroupOf, mem_map_conj_iff] at e'
  apply Subtype.ext
  rw [← QuotientGroup.out_eq' q₁.1, ← QuotientGroup.out_eq' q₂.1]
  apply QuotientGroup.eq.2
  simpa [mul_assoc] using e'

theorem exists_deep {K' K : TwistedSmallLevel T} (S : Finset (TwistedUnitarySimilitudeGroup B C ⧸ K'.K)) :
    ∃ L : TwistedSmallLevel T, L.K ≤ K.K ∧ ∀ q ∈ S, ∀ a ∈ L.K, q.out⁻¹ * a * q.out ∈ K'.K := by
  have hU : IsOpen (((⨅ q ∈ S, K'.K.map (MulAut.conj q.out).toMonoidHom : Subgroup (TwistedUnitarySimilitudeGroup B C))) :
      Set (TwistedUnitarySimilitudeGroup B C)) := by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun q _ => (T.small_isOpen_isCompact _ (T.sm_conj K'.K q.out K'.sm)).1
  obtain ⟨L, hL, hs, -⟩ := T.small_cofinal K.K _ K.sm hU
  refine ⟨⟨L, hs⟩, fun x hx => (hL hx).1, fun q hq a ha => ?_⟩
  have h1 : a ∈ (⨅ q ∈ S, K'.K.map (MulAut.conj q.out).toMonoidHom : Subgroup (TwistedUnitarySimilitudeGroup B C)) :=
    (Subgroup.mem_inf.1 (hL ha)).2
  rw [Subgroup.mem_iInf] at h1
  have h2 := h1 q
  rw [Subgroup.mem_iInf] at h2
  exact mem_map_conj_iff.1 (h2 hq)
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ}

theorem transition_eq_transition_one_of_mem {g : TwistedUnitarySimilitudeGroup B C} {L K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hg : g ∈ K) (h : Adm T g L K) (h' : Adm T 1 L K) :
    tK T g L K h = tK T 1 L K h' := by
  rw [← transition_comp_of_mul_eq h' (adm_mem h.2.1 hg) h (one_mul g), transition_eq_id_of_mem h.2.1 hg, Category.comp_id]

theorem trAbs (hW : WeilCoh W) {Y Z : SmallScheme₃} (c : Y ⟶ Z) (z : Z ⟶ Sp Qb) (hc : IsFiniteEtale c) (hz : SP (N - 1) z)
    {g : TwistedUnitarySimilitudeGroup B C} {K' K : TwistedSmallLevel T} (hadm : Adm T g K'.K K.K) (eY : GeometricLevelFibre T K'.K ≅ Y) (eZ : GeometricLevelFibre T K.K ≅ Z)
    (hZ : eZ.hom ≫ z = yK T K.K) (hYZ : eY.hom ≫ c = tK T g K'.K K.K hadm ≫ eZ.hom) (u : W.H Y i) :
    ofK T W i K (W.pull eZ.hom i (W.tr c i u)) =
      ∑ q ∈ (finite_cosets_of_admissible hadm).toFinset, RR hW K q.out (ofK T W i K' (W.pull eY.hom i u)) := by
  obtain ⟨L, hLK, hL⟩ := exists_deep (K' := K') (K := K) (finite_cosets_of_admissible hadm).toFinset
  have hq : ∀ q : (finite_cosets_of_admissible hadm).toFinset, Adm T q.1.out L.K K'.K := fun q => ⟨L.sm, K'.sm, hL q.1 q.2⟩
  have hb : Adm T 1 L.K K.K := adm_one L.sm K.sm hLK
  have hSg : ∀ q : (finite_cosets_of_admissible hadm).toFinset, q.1.out * g ∈ K.K := fun q => by
    have := q.2; rw [Set.Finite.mem_toFinset] at this; exact this
  have key := hW.pull_tr z c (tK T 1 L.K K.K hb ≫ eZ.hom) (finite_cosets_of_admissible hadm).toFinset
    (fun q => tK T q.1.out L.K K'.K (hq q) ≫ eY.hom) (N - 1) hz
    (by rw [Category.assoc, hZ, transition_comp_structureMap]; exact smoothProper_structureMap L.sm) hc
    (fun q => by
      rw [Category.assoc, hYZ, ← Category.assoc, transition_comp₂ (hq q) hadm (adm_mul (hq q) hadm),
        transition_eq_transition_one_of_mem (hSg q) _ hb])
    (fun p x hp hx => by
      have hp' : p ≫ yK T L.K = 𝟙 _ := by simp only [Category.assoc] at hp; rwa [hZ, transition_comp_structureMap] at hp
      obtain ⟨P, rfl⟩ := levelSection_surjective L.sm p hp'
      have hx' : (x ≫ eY.inv) ≫ tK T g K'.K K.K hadm = levelSection T L.K P ≫ tK T 1 L.K K.K hb := by
        rw [← cancel_mono eZ.hom]; simp only [Category.assoc]; rw [← hYZ, eY.inv_hom_id_assoc, hx]
      have hxs : (x ≫ eY.inv) ≫ yK T K'.K = 𝟙 _ := by
        rw [← transition_comp_structureMap hadm, ← Category.assoc, hx', Category.assoc, transition_comp_structureMap, levelSection_comp_structureMap]
      obtain ⟨Q, hQ⟩ := levelSection_surjective K'.sm _ hxs
      rw [hQ, levelSection_comp_transition, levelSection_comp_transition, T.act_one] at hx'
      obtain ⟨a, ha, haQ⟩ := (levelSection_eq_iff K.sm _ _).1 hx'.symm
      have hQ' : Q = T.act P (a * g⁻¹) := by rw [T.act_mul, ← haQ, ← T.act_mul, mul_inv_cancel, T.act_one]
      have hxQ : x = levelSection T K'.K Q ≫ eY.hom := by rw [← hQ, Category.assoc, eY.inv_hom_id, Category.comp_id]
      obtain ⟨⟨k', hk'⟩, hk'e⟩ := QuotientGroup.mk_out_eq_mul K'.K (a * g⁻¹)
      have hmem : ((QuotientGroup.mk (a * g⁻¹) : TwistedUnitarySimilitudeGroup B C ⧸ K'.K)) ∈ (finite_cosets_of_admissible hadm).toFinset := by
        rw [Set.Finite.mem_toFinset]; show _ * g ∈ K.K
        rw [hk'e]
        have := K.sm |> fun _ => K.K.mul_mem ha (hadm.2.2 k' hk')
        simpa [mul_assoc] using this
      refine ⟨⟨_, hmem⟩, ?_, ?_⟩
      · show levelSection T L.K P ≫ tK T _ L.K K'.K _ ≫ eY.hom = x
        rw [← Category.assoc, levelSection_comp_transition, hxQ, hk'e, T.act_mul, levelSection_act_of_mem K'.sm _ hk', hQ']
      · rintro ⟨q, hqS⟩ hq2
        have hq3 : levelSection T K'.K (T.act P q.out) = levelSection T K'.K Q := by
          rw [← cancel_mono eY.hom, ← hxQ, ← hq2, ← Category.assoc, levelSection_comp_transition]
        obtain ⟨k'', hk'', hk''e⟩ := (levelSection_eq_iff K'.sm _ _).1 hq3
        rw [← T.act_mul, hQ'] at hk''e
        have hsm := (cjL g K).sm
        have e2 : a * g⁻¹ = q.out * k'' := act_inj hsm hk''e (by
          rw [show (cjL g K).K = K.K.map (MulAut.conj g).toMonoidHom from rfl, mem_map_conj_iff]
          have h1 : q.out * g ∈ K.K := by rw [Set.Finite.mem_toFinset] at hqS; exact hqS
          have := K.K.mul_mem (K.K.inv_mem ha) (K.K.mul_mem h1 (hadm.2.2 k'' hk''))
          simpa [mul_assoc] using this)
        apply Subtype.ext
        show q = QuotientGroup.mk (a * g⁻¹)
        rw [e2, ← QuotientGroup.out_eq' q]
        exact (QuotientGroup.eq.2 (by simpa using hk'')).symm) i
  have e1 := LinearMap.congr_fun key u
  rw [hW.pull_comp, LinearMap.comp_apply, LinearMap.comp_apply] at e1
  rw [← ofLevel_transitionMap K L hLK, fT, transition_congr rfl (adm_one L.sm K.sm hLK) hb, e1, LinearMap.sum_apply, map_sum,
    ← Finset.sum_coe_sort (finite_cosets_of_admissible hadm).toFinset]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [towerRep_ofLevel hW K q.1.out K' L (hq q), hW.pull_comp, LinearMap.comp_apply]
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ}

theorem trK (hW : WeilCoh W) {K' K : TwistedSmallLevel T} (h : Adm T 1 K'.K K.K) (v : LevelCohomology₂ T W i K') :
    ofK T W i K (W.tr (tK T 1 K'.K K.K h) i v) =
      ∑ q ∈ (finite_cosets_of_admissible h).toFinset, RR hW K q.out (ofK T W i K' v) := by
  have := trAbs hW (tK T 1 K'.K K.K h) (yK T K.K) (finiteEtale_transition h) (smoothProper_structureMap K.sm) h (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (i := i) v
  simpa [hW.pull_id] using this

theorem ofLevel_mem_fixedVectors (hW : WeilCoh W) (K₀ K : TwistedSmallLevel T) (v : LevelCohomology₂ T W i K) :
    ofK T W i K v ∈ subgroupFixedVectors K.K (RR hW K₀) := by
  rw [subgroupFixedVectors, Representation.mem_invariants]
  intro a
  show RR hW K₀ a.1 (ofK T W i K v) = _
  rw [towerRep_ofLevel hW K₀ a.1 K K (adm_mem K.sm a.2), transition_eq_id_of_mem K.sm a.2, hW.pull_id]; rfl

theorem mem_fix_iff (hW : WeilCoh W) (K₀ K : TwistedSmallLevel T) (x : TowerCohomologyLimit T W i) :
    x ∈ subgroupFixedVectors K.K (RR hW K₀) ↔ ∀ a ∈ K.K, RR hW K₀ a x = x := by
  rw [subgroupFixedVectors, Representation.mem_invariants]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩


theorem fix_range (hW : WeilCoh W) (K₀ K : TwistedSmallLevel T) (x : TowerCohomologyLimit T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₀)) :
    ∃ v, x = ofK T W i K v := by
  obtain ⟨K₁, y, rfl⟩ := exists_eq_ofLevel K x
  obtain ⟨K₂, h12, hK2⟩ := exists_ge_ge K₁ K
  have h : Adm T 1 K₂.K K.K := adm_one K₂.sm K.sm hK2
  have e := trK hW h (fT T W i K₁ K₂ h12 y)
  rw [ofLevel_transitionMap] at e
  have hfix := (mem_fix_iff hW K₀ K _).1 hx
  have hs : ∀ q ∈ (finite_cosets_of_admissible h).toFinset, RR hW K q.out (ofK T W i K₁ y) = ofK T W i K₁ y := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    have : q.out ∈ K.K := by simpa [Sg] using hq
    exact hfix _ this
  rw [Finset.sum_congr rfl hs, Finset.sum_const] at e
  have hne : ((finite_cosets_of_admissible h).toFinset.card : ℚ_[l]) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    refine ⟨QuotientGroup.mk 1, ?_⟩
    rw [Set.Finite.mem_toFinset]
    obtain ⟨⟨k₂, hk₂⟩, he⟩ := QuotientGroup.mk_out_eq_mul K₂.K (1 : TwistedUnitarySimilitudeGroup B C)
    show _ * 1 ∈ K.K
    rw [he]; simpa using hK2 hk₂
  refine ⟨((finite_cosets_of_admissible h).toFinset.card : ℚ_[l])⁻¹ • W.tr (tK T 1 K₂.K K.K h) i (fT T W i K₁ K₂ h12 y), ?_⟩
  rw [map_smul, e, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem pull_inj (hW : WeilCoh W) {K K₂ : TwistedSmallLevel T} (h : Adm T 1 K₂.K K.K) :
    Function.Injective (W.pull (tK T 1 K₂.K K.K h) i) := by
  have hle : K₂.K ≤ K.K := fun a ha => by simpa using h.2.2 a ha
  have := finIdx K.sm (T.small_isOpen_isCompact _ K₂.sm).1 (H := K₂.K)
  have hm := hW.tr_pull (yK T K.K) (tK T 1 K₂.K K.K h) (N - 1) (Nat.card (K.K ⧸ K₂.K.subgroupOf K.K))
    (smoothProper_structureMap K.sm) (finiteEtale_transition h) (fun p hp => card_fibre K.sm K₂.sm hle p hp) i
  have hne : (Nat.card (K.K ⧸ K₂.K.subgroupOf K.K) : ℚ_[l]) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  intro a b e
  have ha := LinearMap.congr_fun hm a
  have hb := LinearMap.congr_fun hm b
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at ha hb
  rw [e, hb] at ha
  exact smul_right_injective _ hne ha.symm

theorem ofLevel_injective (hW : WeilCoh W) (K : TwistedSmallLevel T) : Function.Injective (ofK T W i K) := by
  have := cohomology_directedSystem (T := T) (W := W) (i := i) hW
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨K₂, h12, hz⟩ := Module.DirectLimit.of.zero_exact hv
  exact pull_inj hW (adm_one K₂.sm K.sm h12) (by rw [map_zero]; exact hz)
end TwistedShimuraCohomology.TowerCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (coe_mul coe_one galMap_bcMap' galMap_comp galMap_id gal_fix)


variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ}

theorem gal_pull_transition (hW : WeilCoh W) (g : G) {g' : TwistedUnitarySimilitudeGroup B C} {K' K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (h : Adm T g' K' K)
    (v : W.H (GeometricLevelFibre T K) i) : W.gal (T.f K') (algebraMap k Qb) i g (W.pull (tK T g' K' K h) i v) =
      W.pull (tK T g' K' K h) i (W.gal (T.f K) (algebraMap k Qb) i g v) := by
  unfold Coh.gal; rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hW.pull_comp, ← hW.pull_comp]
  unfold tK; rw [galMap_bcMap']

def rho (hW : WeilCoh W) (g : G) : Module.End ℚ_[l] (TowerCohomologyLimit T W i) :=
  Module.DirectLimit.lift ℚ_[l] (TwistedSmallLevel T) _ _
    (fun K => ofK T W i K ∘ₗ W.gal (T.f K.K) (algebraMap k Qb) i g) (by
      intro K₁ K₂ h x
      simp only [LinearMap.comp_apply, fT]
      rw [gal_pull_transition hW]; exact ofLevel_transitionMap K₁ K₂ h _)

theorem galoisRep_ofLevel (hW : WeilCoh W) (g : G) (K : TwistedSmallLevel T) (v : LevelCohomology₂ T W i K) :
    rho hW g (ofK T W i K v) = ofK T W i K (W.gal (T.f K.K) (algebraMap k Qb) i g v) := by
  unfold rho
  exact Module.DirectLimit.lift_of (R := ℚ_[l]) (ι := TwistedSmallLevel T) (G := LevelCohomology₂ T W i) (f := fT T W i) _ _ v

theorem rho_one (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) : rho hW (T := T) (W := W) (i := i) 1 = 1 := by
  apply LinearMap.ext; intro x
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel K₀ x
  rw [galoisRep_ofLevel, Coh.gal, coe_one, galMap_id, hW.pull_id]; rfl

theorem rho_mul (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    rho hW (T := T) (W := W) (i := i) (a * b) = rho hW a * rho hW b := by
  apply LinearMap.ext; intro x
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel K₀ x
  rw [Module.End.mul_apply, galoisRep_ofLevel, galoisRep_ofLevel, galoisRep_ofLevel, Coh.gal, Coh.gal, Coh.gal, coe_mul,
    galMap_comp _ _ (gal_fix ha) (gal_fix hb), hW.pull_comp, LinearMap.comp_apply]

theorem rho_comm (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (g : G) (a : TwistedUnitarySimilitudeGroup B C) :
    rho hW (T := T) (W := W) (i := i) g * RR hW K₀ a = RR hW K₀ a * rho hW g := by
  apply LinearMap.ext; intro x
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel K₀ x
  rw [Module.End.mul_apply, Module.End.mul_apply, towerRep_ofLevel hW K₀ a K (cjL a K) (admissible_conjLevel a K), galoisRep_ofLevel,
    galoisRep_ofLevel, towerRep_ofLevel hW K₀ a K (cjL a K) (admissible_conjLevel a K), gal_pull_transition hW]

def ThK (hW : WeilCoh W) (K₀ K : TwistedSmallLevel T) : LevelCohomology₂ T W i K ≃ₗ[ℚ_[l]] subgroupFixedVectors K.K (RR hW K₀ (W := W) (i := i)) :=
  LinearEquiv.ofBijective ((ofK T W i K).codRestrict _ (ofLevel_mem_fixedVectors hW K₀ K))
    ⟨fun a b e => ofLevel_injective hW K (congrArg Subtype.val e), fun x => by
      obtain ⟨v, hv⟩ := fix_range hW K₀ K x.1 x.2
      exact ⟨v, Subtype.ext hv.symm⟩⟩


theorem fd (hW : WeilCoh W) (K₀ K : TwistedSmallLevel T) : Module.Finite ℚ_[l] (subgroupFixedVectors K.K (RR hW K₀ (W := W) (i := i))) := by
  have := (hW.fin (yK T K.K) (N - 1) (smoothProper_structureMap K.sm)).1 i
  exact Module.Finite.equiv (ThK hW K₀ K)

theorem top (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (hi : 2 * (N - 1) < i) : Subsingleton (TowerCohomologyLimit T W i) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨K, v, rfl⟩ := exists_eq_ofLevel K₀ x
  obtain ⟨K', v', rfl⟩ := exists_eq_ofLevel K₀ y
  have h1 := (hW.fin (yK T K.K) (N - 1) (smoothProper_structureMap K.sm)).2 i hi
  have h2 := (hW.fin (yK T K'.K) (N - 1) (smoothProper_structureMap K'.sm)).2 i hi
  rw [Subsingleton.elim v 0, Subsingleton.elim v' 0, map_zero, map_zero]

theorem cont (hW : WeilCoh W) (K₀ K : TwistedSmallLevel T) (x : TowerCohomologyLimit T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₀))
    (u : Module.Dual ℚ_[l] (TowerCohomologyLimit T W i)) : ContinuousOn (fun g => u (rho hW g x)) (Gal k) := by
  obtain ⟨v, rfl⟩ := fix_range hW K₀ K x hx
  simp only [galoisRep_ofLevel]
  exact hW.cont k (T.f K.K) (N - 1) i (T.sp K.K K.sm) v (u ∘ₗ ofK T W i K)
end TwistedShimuraCohomology.TowerCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (isoGen isoGen_gal pullEq subquotient_transfer_of_injective)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}

def eKM (M : Model T E₀ K.K ψ) : GeometricLevelFibre T K.K ≅ bc M.f (LocalizedIntegers.toQ w) := isoGen M.pb

def Th (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) :
    W.H (bc M.f (LocalizedIntegers.toQ w)) i ≃ₗ[ℚ_[l]] subgroupFixedVectors K.K (RR hW K₀ (W := W) (i := i)) :=
  (pullEq hW (eKM M) i).trans (ThK hW K₀ K)

theorem Th_apply (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ M u : TowerCohomologyLimit T W i) = ofK T W i K (W.pull (eKM M).hom i u) := rfl

theorem Th_gal (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {σ : G} (hσ : σ ∈ Gal k)
    (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    rho hW σ (Th hW K₀ M u : TowerCohomologyLimit T W i) = Th hW K₀ M (W.gal M.f (LocalizedIntegers.toQ w) i σ u) := by
  rw [Th_apply, Th_apply, galoisRep_ofLevel, Coh.gal, Coh.gal]
  congr 1
  rw [← LinearMap.comp_apply (W.pull _ i) (W.pull _ i), ← hW.pull_comp,
    ← LinearMap.comp_apply (W.pull (eKM M).hom i), ← hW.pull_comp, eKM, isoGen_gal _ hσ]

theorem unr' (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) (v : Over k w) (hl : (l : Zb) ∉ v.P)
    {g : G} (hg : g ∈ Ine v.P ⊓ Gal k) (x : TowerCohomologyLimit T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₀)) : rho hW g x = x := by
  obtain ⟨u, hu⟩ := (Th hW K₀ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₀ M u : TowerCohomologyLimit T W i) := by rw [hu]
  rw [hx', Th_gal hW K₀ M (Subgroup.mem_inf.1 hg).2, hW.unr k w v M.f (N - 1) i M.sp hl g hg]; rfl

theorem cris' (hW : WeilCoh W) (hC : W.Cris) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) (v : Over k w) {n : ℕ}
    (r : Rep n (Ol l)) (hl : (l : Zb) ∈ v.P) (hr : IsRep (loc k v.P) r)
    (hs : IsSubquotientOfBaseChange (loc k v.P) (rho hW (T := T) (W := W) (i := i)) (subgroupFixedVectors K.K (RR hW K₀)) (gen r)) :
    CrisBox (N - 1) k v.P r := by
  refine hC k w v M.f (N - 1) i n r M.sp hl hr ?_
  exact subquotient_transfer_of_injective _ _ _ _ (Th hW K₀ M) (fun g hg u => Th_gal hW K₀ M (Subgroup.mem_inf.1 hg).2 u) _ hs
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (isoGen isoGen_bcMap isoGen_snd smoothProjective_baseChange)


variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}

structure CorrespondenceExtensionData (M : Model T E₀ K.K ψ) (g : TwistedUnitarySimilitudeGroup B C) (K' : TwistedSmallLevel T) (hle : Adm T 1 K'.K K.K)
    (hadm : Adm T g K'.K K.K) where
  c : IntegralCorrespondence M.f
  j' : T.S K'.K ⟶ c.C
  pb : IsPullback j' (T.f K'.K) c.g (spectrumMap₂ (LocalizedIntegers.toK w))
  h2 : j' ≫ c.c₂ = T.t 1 K'.K K.K hle.1 hle.2.1 hle.2.2 ≫ M.j
  h1 : j' ≫ c.c₁ = T.t g K'.K K.K hadm.1 hadm.2.1 hadm.2.2 ≫ M.j

theorem CorrespondenceExtensionData.genericFibre_correspondence_snd {M : Model T E₀ K.K ψ} {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : CorrespondenceExtensionData M g K' hle hadm) :
    (isoGen D.pb).hom ≫ bcMap (LocalizedIntegers.toQ w) D.c.c₂ D.c.h₂ = tK T 1 K'.K K.K hle ≫ (eKM M).hom :=
  isoGen_bcMap M.pb D.pb _ _ _ _ D.h2
theorem CorrespondenceExtensionData.genericFibre_correspondence_fst {M : Model T E₀ K.K ψ} {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : CorrespondenceExtensionData M g K' hle hadm) :
    (isoGen D.pb).hom ≫ bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁ = tK T g K'.K K.K hadm ≫ (eKM M).hom :=
  isoGen_bcMap M.pb D.pb _ _ _ _ D.h1

theorem CorrespondenceExtensionData.fe1 {M : Model T E₀ K.K ψ} {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : CorrespondenceExtensionData M g K' hle hadm) : IsFiniteEtale (bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁) := by
  have e : bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁ = (isoGen D.pb).inv ≫ tK T g K'.K K.K hadm ≫ (eKM M).hom := by
    rw [← D.genericFibre_correspondence_fst, Iso.inv_hom_id_assoc]
  have := (finiteEtale_transition hadm).1; have := (finiteEtale_transition hadm).2
  rw [e]; exact ⟨inferInstance, inferInstance⟩

theorem op_formula (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T}
    (hadm : Adm T g K'.K K.K) (hle : Adm T 1 K'.K K.K) (D : CorrespondenceExtensionData M g K' hle hadm) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ M (W.op D.c i u) : TowerCohomologyLimit T W i) =
      ∑ q ∈ (finite_cosets_of_admissible hle).toFinset, RR hW K₀ (q.out * g) (Th hW K₀ M u : TowerCohomologyLimit T W i) := by
  rw [Th_apply, Coh.op, LinearMap.comp_apply]
  rw [trAbs hW (bcMap (LocalizedIntegers.toQ w) D.c.c₂ D.c.h₂) (pullback.snd _ _) D.c.fe (smoothProjective_baseChange _ M.sp) hle
    (isoGen D.pb) (eKM M) (isoGen_snd _) D.genericFibre_correspondence_snd]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← LinearMap.comp_apply (W.pull _ i), ← hW.pull_comp, D.genericFibre_correspondence_fst, hW.pull_comp, LinearMap.comp_apply,
    ← towerRep_ofLevel hW K g K K' hadm, map_mul, Module.End.mul_apply]; rfl

theorem transposeCorrespondence_eq_sum_towerRep (hW : WeilCoh W) (K₀ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T}
    (hadm : Adm T g K'.K K.K) (hle : Adm T 1 K'.K K.K) (D : CorrespondenceExtensionData M g K' hle hadm) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₀ M (W.tr (bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁) i (W.pull (bcMap (LocalizedIntegers.toQ w) D.c.c₂ D.c.h₂) i u)) :
      TowerCohomologyLimit T W i) = ∑ q ∈ (finite_cosets_of_admissible hadm).toFinset, RR hW K₀ q.out (Th hW K₀ M u : TowerCohomologyLimit T W i) := by
  rw [Th_apply]
  rw [trAbs hW (bcMap (LocalizedIntegers.toQ w) D.c.c₁ D.c.h₁) (pullback.snd _ _) D.fe1 (smoothProjective_baseChange _ M.sp) hadm
    (isoGen D.pb) (eKM M) (isoGen_snd _) D.genericFibre_correspondence_fst]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← LinearMap.comp_apply (W.pull _ i), ← hW.pull_comp, D.genericFibre_correspondence_snd, hW.pull_comp, LinearMap.comp_apply,
    show W.pull (tK T 1 K'.K K.K hle) i = fT T W i K K' (fun a ha => by simpa using hle.2.2 a ha) from rfl,
    ofLevel_transitionMap]; rfl
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}

def HeckeSupportCosets (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (h : HFn K φ) : Finset (TwistedUnitarySimilitudeGroup B C ⧸ K) := h.2.toFinset
theorem mem_Fs {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) (δ : TwistedUnitarySimilitudeGroup B C ⧸ K) : δ ∈ HeckeSupportCosets φ h ↔ φ δ.out ≠ 0 := by
  rw [HeckeSupportCosets, Set.Finite.mem_toFinset]; rfl

theorem hecke_apply_eq_sum_supportCosets {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    (ρ : TwistedUnitarySimilitudeGroup B C →* Module.End ℚ_[l] V) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) (x : V) :
    hk K ρ φ x = ∑ δ ∈ HeckeSupportCosets φ h, φ δ.out • ρ δ.out x := by
  unfold hk
  rw [finsum_eq_sum_of_support_subset _ (s := HeckeSupportCosets φ h) ?_, LinearMap.sum_apply]
  · rfl
  · intro δ hδ
    rw [Function.mem_support] at hδ
    rw [Finset.mem_coe, mem_Fs]
    intro h0; exact hδ (by rw [h0, zero_smul])

theorem out_smul (a : TwistedUnitarySimilitudeGroup B C) (δ : TwistedUnitarySimilitudeGroup B C ⧸ K) : ∃ c ∈ K, (a • δ).out = a * δ.out * c := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (a * δ.out)
  refine ⟨c, hc, ?_⟩
  have : a • δ = ((a * δ.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  rw [this, e]

theorem phi_smul {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) (δ : TwistedUnitarySimilitudeGroup B C ⧸ K) :
    φ (a • δ).out = φ δ.out := by
  obtain ⟨c, hc, e⟩ := out_smul a δ
  rw [e, (h.1 c hc _).2, (h.1 a ha _).1]

theorem avg {M : Type} [AddCommGroup M] {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) (f : TwistedUnitarySimilitudeGroup B C → M)
    (hf : ∀ y, ∀ c ∈ K, f (y * c) = f y) {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K) :
    ∑ δ ∈ HeckeSupportCosets φ h, φ δ.out • f (a * δ.out) = ∑ δ ∈ HeckeSupportCosets φ h, φ δ.out • f δ.out := by
  refine Finset.sum_nbij' (a • ·) (a⁻¹ • ·) ?_ ?_ ?_ ?_ ?_
  · intro δ hδ; rw [mem_Fs] at *; rwa [phi_smul h ha]
  · intro δ hδ; rw [mem_Fs] at *; rwa [phi_smul h (K.inv_mem ha)]
  · intro δ _; exact inv_smul_smul a δ
  · intro δ _; exact smul_inv_smul a δ
  · intro δ _
    obtain ⟨c, hc, e⟩ := out_smul a δ
    rw [phi_smul h ha, e, hf _ c hc]

theorem fwd {M : Type} [AddCommGroup M] {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) (f : TwistedUnitarySimilitudeGroup B C → M)
    (hf : ∀ y, ∀ c ∈ K, f (y * c) = f y) {K₀ : Subgroup (TwistedUnitarySimilitudeGroup B C)} (S : Finset (TwistedUnitarySimilitudeGroup B C ⧸ K₀))
    (hS : ∀ q ∈ S, q.out ∈ K) :
    ∑ q ∈ S, ∑ δ ∈ HeckeSupportCosets φ h, φ δ.out • f (q.out * δ.out) = S.card • ∑ δ ∈ HeckeSupportCosets φ h, φ δ.out • f δ.out := by
  rw [Finset.sum_congr rfl fun q hq => avg h f hf (hS q hq), Finset.sum_const]

theorem exists_level_conj_mem_of_finset (K : TwistedSmallLevel T) (X : Finset (TwistedUnitarySimilitudeGroup B C)) :
    ∃ L : TwistedSmallLevel T, L.K ≤ K.K ∧ ∀ x ∈ X, ∀ a ∈ L.K, x⁻¹ * a * x ∈ K.K := by
  have hU : IsOpen (((⨅ x ∈ X, K.K.map (MulAut.conj x).toMonoidHom : Subgroup (TwistedUnitarySimilitudeGroup B C))) :
      Set (TwistedUnitarySimilitudeGroup B C)) := by
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ => (T.small_isOpen_isCompact _ (T.sm_conj K.K x K.sm)).1
  obtain ⟨L, hL, hs, -⟩ := T.small_cofinal K.K _ K.sm hU
  refine ⟨⟨L, hs⟩, fun x hx => (hL hx).1, fun x hx a ha => ?_⟩
  have h1 : a ∈ (⨅ x ∈ X, K.K.map (MulAut.conj x).toMonoidHom : Subgroup (TwistedUnitarySimilitudeGroup B C)) :=
    (Subgroup.mem_inf.1 (hL ha)).2
  rw [Subgroup.mem_iInf] at h1
  have h2 := h1 x
  rw [Subgroup.mem_iInf] at h2
  exact mem_map_conj_iff.1 (h2 hx)

theorem mem_S1 {K₀ K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {h : Adm T 1 K₀ K} {q : TwistedUnitarySimilitudeGroup B C ⧸ K₀}
    (hq : q ∈ (finite_cosets_of_admissible h).toFinset) : q.out ∈ K := by
  rw [Set.Finite.mem_toFinset] at hq; simpa [Sg] using hq
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}

structure DeepLevelCorrespondences (M : Model T E₀ K.K ψ) (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (h : HFn K.K φ) where
  K₀ : TwistedSmallLevel T
  le : Adm T 1 K₀.K K.K
  adm : ∀ δ ∈ HeckeSupportCosets φ h, Adm T δ.out K₀.K K.K
  D : ∀ δ : HeckeSupportCosets φ h, CorrespondenceExtensionData M δ.1.out K₀ le (adm δ.1 δ.2)

theorem nonempty_deepLevelCorrespondences (M : Model T E₀ K.K ψ) (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (h : HFn K.K φ) : Nonempty (DeepLevelCorrespondences M φ h) := by
  obtain ⟨L, hLK, hL⟩ := exists_level_conj_mem_of_finset K ((HeckeSupportCosets φ h).image Quotient.out)
  have adm : ∀ δ ∈ HeckeSupportCosets φ h, Adm T δ.out L.K K.K :=
    fun δ hδ => ⟨L.sm, K.sm, hL _ (Finset.mem_image_of_mem _ hδ)⟩
  refine ⟨⟨L, adm_one L.sm K.sm hLK, adm, fun δ => Classical.choice ?_⟩⟩
  obtain ⟨c, j', hpb, h2, h1⟩ := M.corr δ.1.out L.K L.sm K.sm (adm_one L.sm K.sm hLK).2.2 (adm δ.1 δ.2).2.2
  exact ⟨⟨c, j', hpb, h2, h1⟩⟩

theorem correspondence_eq_card_smul_hecke (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ}
    (H : DeepLevelCorrespondences M φ h) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • (Th hW K₁ M (W.op (H.D δ).c i u) : TowerCohomologyLimit T W i) =
      (finite_cosets_of_admissible H.le).toFinset.card • hk K.K (RR hW K₁) φ (Th hW K₁ M u : TowerCohomologyLimit T W i) := by
  set x : TowerCohomologyLimit T W i := (Th hW K₁ M u : TowerCohomologyLimit T W i)
  have hx : ∀ c ∈ K.K, RR hW K₁ c x = x := (mem_fix_iff hW K₁ K x).1 (Th hW K₁ M u).2
  have e1 : ∀ δ : HeckeSupportCosets φ h, (Th hW K₁ M (W.op (H.D δ).c i u) : TowerCohomologyLimit T W i) =
      ∑ q ∈ (finite_cosets_of_admissible H.le).toFinset, RR hW K₁ (q.out * δ.1.out) x :=
    fun δ => op_formula hW K₁ M (H.adm δ.1 δ.2) H.le (H.D δ) u
  simp_rw [e1, Finset.smul_sum]
  rw [Finset.sum_comm, hecke_apply_eq_sum_supportCosets]
  rw [Finset.sum_congr rfl fun q _ => (Finset.sum_coe_sort (HeckeSupportCosets φ h)
    (fun δ => φ δ.out • RR hW K₁ (q.out * δ.out) x))]
  exact fwd h (fun y => RR hW K₁ y x) (fun y c hc => by rw [map_mul, Module.End.mul_apply, hx c hc]) _
    (fun q hq => mem_S1 (T := T) (h := H.le) hq)
end TwistedShimuraCohomology.TowerCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (ptJ genericFibrePoint_injective exists_eq_genericFibrePoint red_unique)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}




theorem red_K (M : Model T E₀ K.K ψ) (v : Over k w) (p : T.Pt) {a : TwistedUnitarySimilitudeGroup B C} (ha : a ∈ K.K) :
    M.red v (T.act p a) = M.red v p := by
  have e : T.pt K.K (T.act p a) = T.pt K.K p := ((T.pt_eq K.K p _ K.sm).2 ⟨a, ha, rfl⟩).symm
  exact red_unique v M.sp.2 (M.red_spec v (T.act p a) (ptJ M.pb (T.pt K.K p)) (by rw [← e]; rfl))
    (M.red_spec v p (ptJ M.pb (T.pt K.K p)) rfl)

theorem reduction_modelPoint_iff (M : Model T E₀ K.K ψ) (v : Over k w) (p : T.Pt) (z : Pts M.f v.toRes) :
    v.Red (ptJ M.pb (T.pt K.K p)) z ↔ z = M.red v p :=
  ⟨fun hz => red_unique v M.sp.2 hz (M.red_spec v p _ rfl),
    fun hz => hz ▸ M.red_spec v p _ rfl⟩

theorem modelPoint_map_snd {M : Model T E₀ K.K ψ} {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : CorrespondenceExtensionData M g K' hle hadm) (p : T.Pt) : (ptJ D.pb (T.pt K'.K p)).map D.c.c₂ D.c.h₂ = ptJ M.pb (T.pt K.K p) := by
  apply Subtype.ext
  show (T.pt K'.K p).1 ≫ D.j' ≫ D.c.c₂ = (T.pt K.K p).1 ≫ M.j
  rw [D.h2, ← Category.assoc, T.pt_t, T.act_one]

theorem modelPoint_map_fst {M : Model T E₀ K.K ψ} {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T} {hle : Adm T 1 K'.K K.K}
    {hadm : Adm T g K'.K K.K} (D : CorrespondenceExtensionData M g K' hle hadm) (p : T.Pt) : (ptJ D.pb (T.pt K'.K p)).map D.c.c₁ D.c.h₁ = ptJ M.pb (T.pt K.K (T.act p g)) := by
  apply Subtype.ext
  show (T.pt K'.K p).1 ≫ D.j' ≫ D.c.c₁ = (T.pt K.K (T.act p g)).1 ≫ M.j
  rw [D.h1, ← Category.assoc, T.pt_t]

set_option maxHeartbeats 1000000 in
theorem cnt_eq (M : Model T E₀ K.K ψ) (v : Over k w) {g : TwistedUnitarySimilitudeGroup B C} {K' : TwistedSmallLevel T} (hadm : Adm T g K'.K K.K)
    (hle : Adm T 1 K'.K K.K) (D : CorrespondenceExtensionData M g K' hle hadm) (p : T.Pt) (Tp : Pts M.f v.toRes → Prop) :
    D.c.cnt v (ptJ M.pb (T.pt K.K p)) Tp =
      ((finite_cosets_of_admissible hle).toFinset.filter (fun q => Tp (M.red v (T.act p (q.out * g))))).card := by
  unfold IntegralCorrespondence.cnt
  rw [← Nat.card_eq_finsetCard]
  symm
  have hS : ∀ q ∈ (finite_cosets_of_admissible hle).toFinset.filter (fun q => Tp (M.red v (T.act p (q.out * g)))),
      q.out ∈ K.K ∧ Tp (M.red v (T.act p (q.out * g))) := fun q hq => by
    rw [Finset.mem_filter] at hq; exact ⟨mem_S1 (T := T) (h := hle) hq.1, hq.2⟩
  refine Nat.card_congr (Equiv.ofBijective (fun q => ⟨ptJ D.pb (T.pt K'.K (T.act p q.1.out)), ?_, ?_⟩) ⟨?_, ?_⟩)
  · rw [modelPoint_map_snd D]
    congr 1; exact ((T.pt_eq K.K p _ K.sm).2 ⟨_, (hS q.1 q.2).1, rfl⟩).symm
  · refine ⟨M.red v (T.act p (q.1.out * g)), ?_, (hS q.1 q.2).2⟩
    rw [modelPoint_map_fst D, reduction_modelPoint_iff, ← T.act_mul]
  · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ e
    have e' := genericFibrePoint_injective D.pb (congrArg Subtype.val e)
    obtain ⟨c, hc, hce⟩ := (T.pt_eq K'.K _ _ K'.sm).1 e'
    rw [← T.act_mul] at hce
    have hcK : c ∈ K.K := by simpa using hle.2.2 c hc
    have hq : q₂.out = q₁.out * c := act_inj K.sm hce
      (K.K.mul_mem (K.K.inv_mem (hS q₂ h₂).1) (K.K.mul_mem (hS q₁ h₁).1 hcK))
    apply Subtype.ext
    show q₁ = q₂
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    apply QuotientGroup.eq.2
    rw [hq]; simpa using hc
  · rintro ⟨y, hy2, z, hz, hTz⟩
    obtain ⟨x', rfl⟩ := exists_eq_genericFibrePoint D.pb y
    obtain ⟨P, rfl⟩ := T.pt_surj K'.K K'.sm x'
    rw [modelPoint_map_snd D] at hy2
    have hy3 : T.pt K.K p = T.pt K.K P := (genericFibrePoint_injective M.pb hy2).symm
    obtain ⟨a, ha, hPa⟩ := (T.pt_eq K.K p P K.sm).1 hy3
    subst hPa
    rw [modelPoint_map_fst D, reduction_modelPoint_iff] at hz
    obtain ⟨⟨c₀, hc₀⟩, hce⟩ := QuotientGroup.mk_out_eq_mul K'.K a
    have hc₀K : c₀ ∈ K.K := by simpa using hle.2.2 c₀ hc₀
    have hmem : (QuotientGroup.mk a : TwistedUnitarySimilitudeGroup B C ⧸ K'.K) ∈
        (finite_cosets_of_admissible hle).toFinset.filter (fun q => Tp (M.red v (T.act p (q.out * g)))) := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨show _ * 1 ∈ K.K by rw [hce, mul_one]; exact K.K.mul_mem ha hc₀K, ?_⟩
      rw [hce, show a * c₀ * g = a * g * (g⁻¹ * c₀ * g) by group, T.act_mul, red_K M v _ (hadm.2.2 c₀ hc₀),
        T.act_mul, ← hz]
      exact hTz
    refine ⟨⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    show ptJ D.pb (T.pt K'.K (T.act p (QuotientGroup.mk a : TwistedUnitarySimilitudeGroup B C ⧸ K'.K).out)) = _
    rw [hce, T.act_mul]
    congr 1; exact ((T.pt_eq K'.K _ _ K'.sm).2 ⟨c₀, hc₀, rfl⟩).symm
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (smoothProjective_baseChange)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}

theorem S1_ne {K₀ K : TwistedSmallLevel T} (h : Adm T 1 K₀.K K.K) : ((finite_cosets_of_admissible h).toFinset.card : ℚ_[l]) ≠ 0 := by
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨QuotientGroup.mk 1, ?_⟩
  rw [Set.Finite.mem_toFinset]
  obtain ⟨⟨k₂, hk₂⟩, he⟩ := QuotientGroup.mk_out_eq_mul K₀.K (1 : TwistedUnitarySimilitudeGroup B C)
  show _ * 1 ∈ K.K
  rw [he]; simpa using h.2.2 k₂ hk₂

theorem hecke_mem_fixedVectors_towerRep (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ}
    (H : DeepLevelCorrespondences M φ h) (x : TowerCohomologyLimit T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) :
    hk K.K (RR hW K₁) φ x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)) := by
  obtain ⟨u, hu⟩ := (Th hW K₁ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₁ M u : TowerCohomologyLimit T W i) := by rw [hu]
  have e := correspondence_eq_card_smul_hecke hW K₁ M H u
  rw [← hx', ← Nat.cast_smul_eq_nsmul ℚ_[l]] at e
  have hne := S1_ne (l := l) H.le
  have e2 : hk K.K (RR hW K₁) φ x = ((finite_cosets_of_admissible H.le).toFinset.card : ℚ_[l])⁻¹ •
      ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • (Th hW K₁ M (W.op (H.D δ).c i u) : TowerCohomologyLimit T W i) := by
    rw [e, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun δ _ =>
    zsmul_mem (Th hW K₁ M (W.op (H.D δ).c i u)).2 _)

theorem rho_stable (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (τ : G) (x : TowerCohomologyLimit T W i) (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) :
    rho hW τ x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)) := by
  rw [mem_fix_iff] at *
  intro a ha
  have := LinearMap.congr_fun (rho_comm hW K₁ τ a) x
  rw [Module.End.mul_apply, Module.End.mul_apply, hx a ha] at this
  exact this.symm

theorem finite_cohomology_genericFibre (hW : WeilCoh W) (M : Model T E₀ K.K ψ) : Module.Finite ℚ_[l] (W.H (bc M.f (LocalizedIntegers.toQ w)) i) :=
  (hW.fin (pullback.snd _ _) (N - 1) (smoothProjective_baseChange _ M.sp)).1 i

theorem card_mul_traceOn_hecke (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ}
    (H : DeepLevelCorrespondences M φ h) {τ : G} (hτ : τ ∈ Gal k) :
    ((finite_cosets_of_admissible H.le).toFinset.card : ℚ_[l]) *
        trOn (subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i))) (hk K.K (RR hW K₁) φ * rho hW τ) =
      ∑ δ : HeckeSupportCosets φ h, (φ δ.1.out : ℚ_[l]) *
        LinearMap.trace ℚ_[l] _ (W.op (H.D δ).c i * W.gal M.f (LocalizedIntegers.toQ w) i τ) := by
  set A : Module.End ℚ_[l] (TowerCohomologyLimit T W i) := hk K.K (RR hW K₁) φ * rho hW τ with hA
  have hst : ∀ x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)), A x ∈ subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i)) :=
    fun x hx => by
      rw [hA, Module.End.mul_apply]; exact hecke_mem_fixedVectors_towerRep hW K₁ M H _ (rho_stable hW K₁ τ x hx)
  have := finite_cohomology_genericFibre (i := i) hW M
  have := fd (i := i) hW K₁ K
  rw [trOn, dif_pos hst]
  set Bop : Module.End ℚ_[l] (W.H (bc M.f (LocalizedIntegers.toQ w)) i) :=
    ∑ δ : HeckeSupportCosets φ h, (φ δ.1.out : ℚ_[l]) • (W.op (H.D δ).c i * W.gal M.f (LocalizedIntegers.toQ w) i τ) with hB
  have key : (Th hW K₁ M).conj Bop = ((finite_cosets_of_admissible H.le).toFinset.card : ℚ_[l]) • A.restrict hst := by
    apply LinearMap.ext; intro x
    obtain ⟨u, rfl⟩ := (Th hW K₁ M).surjective x
    apply Subtype.ext
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    show (Th hW K₁ M (Bop u) : TowerCohomologyLimit T W i) = ((finite_cosets_of_admissible H.le).toFinset.card : ℚ_[l]) •
      A (Th hW K₁ M u : TowerCohomologyLimit T W i)
    rw [hA, Module.End.mul_apply, Th_gal hW K₁ M hτ, Nat.cast_smul_eq_nsmul, ← correspondence_eq_card_smul_hecke hW K₁ M H]
    simp only [hB, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum,
      Submodule.coe_sum, Int.cast_smul_eq_zsmul]
    exact Finset.sum_congr rfl fun δ _ => by rw [map_zsmul]; rfl
  have e := congrArg (LinearMap.trace ℚ_[l] _) key
  rw [LinearMap.trace_conj', map_smul, smul_eq_mul] at e
  rw [← e, hB, map_sum]
  exact Finset.sum_congr rfl fun δ _ => by rw [map_smul, smul_eq_mul]
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (ptJ sum_fin)


variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}

theorem cnt_sum (M : Model T E₀ K.K ψ) (v : Over k w) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ} (H : DeepLevelCorrespondences M φ h)
    (p : T.Pt) (Tp : Pts M.f v.toRes → Prop) :
    ∑ δ : HeckeSupportCosets φ h, φ δ.1.out * (((H.D δ).c.cnt v (ptJ M.pb (T.pt K.K p)) Tp : ℕ) : ℤ) =
      ((finite_cosets_of_admissible H.le).toFinset.card : ℤ) *
        ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K.K, if Tp (M.red v (T.act p δ.out)) then φ δ.out else 0 := by
  let f : TwistedUnitarySimilitudeGroup B C → ℤ := fun y => if Tp (M.red v (T.act p y)) then 1 else 0
  have hf : ∀ y, ∀ c ∈ K.K, f (y * c) = f y := fun y c hc => by
    simp only [f]; rw [T.act_mul, red_K M v _ hc]
  have e1 : ∀ δ : HeckeSupportCosets φ h, (((H.D δ).c.cnt v (ptJ M.pb (T.pt K.K p)) Tp : ℕ) : ℤ) =
      ∑ q ∈ (finite_cosets_of_admissible H.le).toFinset, f (q.out * δ.1.out) := fun δ => by
    rw [cnt_eq M v (H.adm δ.1 δ.2) H.le (H.D δ) p Tp, Finset.card_filter]; push_cast; rfl
  have e2 : (∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K.K, if Tp (M.red v (T.act p δ.out)) then φ δ.out else 0) =
      ∑ δ ∈ HeckeSupportCosets φ h, φ δ.out • f δ.out := by
    rw [finsum_eq_sum_of_support_subset _ (s := HeckeSupportCosets φ h)]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [f]; split_ifs <;> simp
    · intro δ hδ
      rw [Function.mem_support] at hδ
      rw [Finset.mem_coe, mem_Fs]
      intro h0; exact hδ (by simp [h0])
  have h3 := fwd h f hf (finite_cosets_of_admissible H.le).toFinset (fun q hq => mem_S1 (T := T) (h := H.le) hq)
  rw [nsmul_eq_mul] at h3
  rw [e2, ← h3]
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_coe_sort (HeckeSupportCosets φ h) (fun δ => φ δ.out • f (q.out * δ.out))]
  rfl

theorem eventually_lefschetz_trace_formula (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) (v : Over k w) {φ : TwistedUnitarySimilitudeGroup B C → ℤ}
    (h : HFn K.K φ) {σ : G} (hl : (l : Zb) ∉ v.P) (hσ : IsFrob k v.P σ) :
    ∀ᶠ r in atTop, ∑ i ∈ Finset.range (2 * (N - 1) + 1), (-1) ^ i *
      trOn (subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i))) (hk K.K (RR hW K₁) φ * rho hW (σ⁻¹ ^ r)) =
        (M.fix v φ r : ℚ_[l]) := by
  obtain ⟨H⟩ := nonempty_deepLevelCorrespondences M φ h
  let s : Pts M.f v.toRes → Pts M.f (LocalizedIntegers.toQ w) := fun z => ptJ M.pb (T.pt K.K (M.red_surj v z).choose)
  have hs : ∀ z, v.Red (s z) z := fun z => (reduction_modelPoint_iff M v _ z).2 (M.red_surj v z).choose_spec.symm
  have ev := fun δ : HeckeSupportCosets φ h => hW.lefschetzWeights k w v M.f (N - 1) (H.D δ).c s σ M.sp hl hσ hs
  filter_upwards [Filter.eventually_all.2 ev] with r hr
  have hτ : σ⁻¹ ^ r ∈ Gal k := Subgroup.pow_mem _ (Subgroup.inv_mem _ hσ.1) r
  apply mul_left_cancel₀ (S1_ne (l := l) H.le)
  have hn : (finite_cosets_of_admissible H.le).toFinset.card ≠ 0 := fun h0 => S1_ne (l := l) H.le (by simp [h0])
  have key := sum_fin (R := ℚ_[l]) (fun δ : HeckeSupportCosets φ h => φ δ.1.out)
    (fun δ z => (H.D δ).c.cnt v (s z) (fun z' => v.Fr r z' z))
    (fun z => ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K.K, if v.Fr r (M.red v (T.act (M.red_surj v z).choose δ.out)) z then φ δ.out else 0)
    _ hn (fun δ => (hr δ).1)
    (fun z => cnt_sum M v H (M.red_surj v z).choose (fun z' => v.Fr r z' z))
  rw [show (M.fix v φ r : ℤ) = ∑ᶠ z, ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K.K,
      if v.Fr r (M.red v (T.act (M.red_surj v z).choose δ.out)) z then φ δ.out else 0 from rfl, ← key]
  simp_rw [← (fun δ => (hr δ).2)]
  rw [Finset.mul_sum]
  have e3 : ∀ i ∈ Finset.range (2 * (N - 1) + 1), ((finite_cosets_of_admissible H.le).toFinset.card : ℚ_[l]) * ((-1) ^ i *
      trOn (subgroupFixedVectors K.K (RR hW K₁ (W := W) (i := i))) (hk K.K (RR hW K₁) φ * rho hW (σ⁻¹ ^ r))) =
      ∑ δ : HeckeSupportCosets φ h, (φ δ.1.out : ℚ_[l]) * ((-1) ^ i *
        LinearMap.trace ℚ_[l] _ (W.op (H.D δ).c i * W.gal M.f (LocalizedIntegers.toQ w) i (σ⁻¹ ^ r))) := fun i _ => by
    rw [mul_left_comm, card_mul_traceOn_hecke hW K₁ M H hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  rw [Finset.sum_congr rfl e3, Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => by rw [Finset.mul_sum]
end TwistedShimuraCohomology.TowerCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {K K₀ : Subgroup (TwistedUnitarySimilitudeGroup B C)}

def pi (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀) : TwistedUnitarySimilitudeGroup B C ⧸ K := ((q.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K)
def dd (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀) : TwistedUnitarySimilitudeGroup B C ⧸ K := ((q.out⁻¹ : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K)

theorem out_mul_inverseCoset_mem (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀) : q.out * (dd K q).out ∈ K := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out⁻¹ : TwistedUnitarySimilitudeGroup B C)
  rw [dd, e]; simpa using hc

theorem eq_inverseCoset {q : TwistedUnitarySimilitudeGroup B C ⧸ K₀} {δ : TwistedUnitarySimilitudeGroup B C ⧸ K} (h : q.out * δ.out ∈ K) : δ = dd K q := by
  rw [dd, ← QuotientGroup.out_eq' δ]
  apply QuotientGroup.eq.2
  have := K.inv_mem h
  simpa [mul_inv_rev] using this

theorem apply_inverseCoset_out {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀) : φ (dd K q).out = φ q.out⁻¹ := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out⁻¹ : TwistedUnitarySimilitudeGroup B C)
  rw [dd, e]; exact (h.1 c hc _).2

theorem phi_pi {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K φ) (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀) : φ (pi K q).out⁻¹ = φ q.out⁻¹ := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out : TwistedUnitarySimilitudeGroup B C)
  rw [pi, e, mul_inv_rev]; exact (h.1 _ (K.inv_mem hc) _).1

theorem F_pi {M : Type} (f : TwistedUnitarySimilitudeGroup B C → M) (hf : ∀ y, ∀ c ∈ K, f (y * c) = f y) (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀) :
    f (pi K q).out = f q.out := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K (q.out : TwistedUnitarySimilitudeGroup B C)
  rw [pi, e]; exact hf _ _ hc

theorem pi_mk (hle : K₀ ≤ K) (y : TwistedUnitarySimilitudeGroup B C) : pi K ((y : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀) = (y : TwistedUnitarySimilitudeGroup B C ⧸ K) := by
  obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ y
  rw [pi, e]
  apply QuotientGroup.eq.2
  simpa using K.inv_mem (hle hc)

theorem card_fib (hle : K₀ ≤ K) (S₁ Q : Finset (TwistedUnitarySimilitudeGroup B C ⧸ K₀)) (hS : ∀ q, q ∈ S₁ ↔ q.out ∈ K)
    (ε : TwistedUnitarySimilitudeGroup B C ⧸ K) (hQ : ∀ q, pi K q = ε → q ∈ Q) :
    (Q.filter (fun q => pi K q = ε)).card = S₁.card := by
  symm
  refine Finset.card_nbij' (fun q' => ((ε.out * q'.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀))
    (fun q => ((ε.out⁻¹ * q.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀)) ?_ ?_ ?_ ?_
  · intro q' hq'
    have hq'K := (hS q').1 hq'
    have hp : pi K ((ε.out * q'.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀) = ε := by
      rw [pi_mk hle, ← QuotientGroup.out_eq' ε]
      apply QuotientGroup.eq.2
      simpa using K.inv_mem hq'K |> fun x => by simpa using K.inv_mem x
    rw [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hQ _ hp, hp⟩
  · intro q hq
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hq
    have h1 : ε.out⁻¹ * q.out ∈ K := by
      have := hq.2
      rw [pi, ← QuotientGroup.out_eq' ε] at this
      have := QuotientGroup.eq.1 this
      simpa using K.inv_mem this
    rw [Finset.mem_coe, hS]
    obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ (ε.out⁻¹ * q.out)
    rw [e]; exact K.mul_mem h1 (hle hc)
  · intro q' _
    obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ (ε.out * q'.out)
    show ((ε.out⁻¹ * (((ε.out * q'.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀)).out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀) = q'
    rw [e, ← QuotientGroup.out_eq' q']
    apply QuotientGroup.eq.2
    simpa [mul_assoc] using K₀.inv_mem hc |> fun x => by simpa using K₀.inv_mem x
  · intro q _
    obtain ⟨⟨c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul K₀ (ε.out⁻¹ * q.out)
    show ((ε.out * (((ε.out⁻¹ * q.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀)).out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K₀) = q
    rw [e]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    apply QuotientGroup.eq.2
    simpa [mul_assoc] using K₀.inv_mem hc
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {K K₀ : TwistedSmallLevel T}

def InverseSupportCosets {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ} (adm : ∀ δ ∈ HeckeSupportCosets φ h, Adm T δ.out K₀.K K.K) :
    Finset (TwistedUnitarySimilitudeGroup B C ⧸ K₀.K) :=
  (Finset.univ : Finset (HeckeSupportCosets φ h)).biUnion fun δ => (finite_cosets_of_admissible (adm δ.1 δ.2)).toFinset

theorem mem_inverseSupportCosets {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ} (adm : ∀ δ ∈ HeckeSupportCosets φ h, Adm T δ.out K₀.K K.K)
    (q : TwistedUnitarySimilitudeGroup B C ⧸ K₀.K) : q ∈ InverseSupportCosets adm ↔ φ q.out⁻¹ ≠ 0 := by
  simp only [InverseSupportCosets, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨δ, hδ⟩
    have e := eq_inverseCoset (K := K.K) (δ := δ.1) (q := q) hδ
    rw [← apply_inverseCoset_out h q, ← e]
    exact (mem_Fs h _).1 δ.2
  · intro hq
    exact ⟨⟨dd K.K q, (mem_Fs h _).2 (by rwa [apply_inverseCoset_out h])⟩, out_mul_inverseCoset_mem q⟩

theorem heckeFunction_comp_inv {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K.K φ) : HFn K.K (fun g => φ g⁻¹) := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · simp only [mul_inv_rev]; exact (h.1 _ (K.K.inv_mem ha) _).2
  · simp only [mul_inv_rev]; exact (h.1 _ (K.K.inv_mem ha) _).1
  · obtain ⟨L, hLK, hL⟩ := exists_level_conj_mem_of_finset K ((HeckeSupportCosets φ h).image Quotient.out)
    have adm : ∀ δ ∈ HeckeSupportCosets φ h, Adm T δ.out L.K K.K :=
      fun δ hδ => ⟨L.sm, K.sm, hL _ (Finset.mem_image_of_mem _ hδ)⟩
    refine (((InverseSupportCosets adm).image (pi K.K)).finite_toSet).subset fun ε hε => ?_
    rw [Finset.coe_image]
    refine ⟨((ε.out : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ L.K), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_inverseSupportCosets, ← phi_pi h, pi_mk hLK, QuotientGroup.out_eq']
      exact hε
    · rw [pi_mk hLK, QuotientGroup.out_eq']

theorem transp {M : Type} [AddCommGroup M] {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ}
    (adm : ∀ δ ∈ HeckeSupportCosets φ h, Adm T δ.out K₀.K K.K) (hle : Adm T 1 K₀.K K.K) (f : TwistedUnitarySimilitudeGroup B C → M)
    (hf : ∀ y, ∀ c ∈ K.K, f (y * c) = f y) :
    ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • ∑ q ∈ (finite_cosets_of_admissible (adm δ.1 δ.2)).toFinset, f q.out =
      (finite_cosets_of_admissible hle).toFinset.card • ∑ ε ∈ HeckeSupportCosets (fun g => φ g⁻¹) (heckeFunction_comp_inv h), φ ε.out⁻¹ • f ε.out := by
  have hK : K₀.K ≤ K.K := fun a ha => by simpa using hle.2.2 a ha
  have e1 : ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • ∑ q ∈ (finite_cosets_of_admissible (adm δ.1 δ.2)).toFinset, f q.out =
      ∑ q ∈ InverseSupportCosets adm, φ q.out⁻¹ • f q.out := by
    rw [InverseSupportCosets, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Set.Finite.mem_toFinset] at hq
      have e := eq_inverseCoset (K := K.K) (δ := δ.1) (q := q) hq
      rw [← apply_inverseCoset_out h q, ← e]
    · intro δ₁ _ δ₂ _ hne
      refine Finset.disjoint_left.2 fun q h₁ h₂ => hne ?_
      rw [Set.Finite.mem_toFinset] at h₁ h₂
      exact Subtype.ext ((eq_inverseCoset (K := K.K) h₁).trans (eq_inverseCoset (K := K.K) h₂).symm)
  have e2 : ∑ q ∈ InverseSupportCosets adm, φ q.out⁻¹ • f q.out =
      ∑ q ∈ InverseSupportCosets adm, (fun ε : TwistedUnitarySimilitudeGroup B C ⧸ K.K => φ ε.out⁻¹ • f ε.out) (pi K.K q) :=
    Finset.sum_congr rfl fun q _ => by simp only [phi_pi h q, F_pi f hf q]
  have hm : ∀ q ∈ InverseSupportCosets adm, pi K.K q ∈ HeckeSupportCosets (fun g => φ g⁻¹) (heckeFunction_comp_inv h) := fun q hq => by
    rw [mem_Fs]; show φ (pi K.K q).out⁻¹ ≠ 0
    rw [phi_pi h]; exact (mem_inverseSupportCosets adm q).1 hq
  rw [e1, e2, ← Finset.sum_fiberwise_of_maps_to hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε hε => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ ε.out⁻¹ • f ε.out) (fun q hq => by
    rw [(Finset.mem_filter.1 hq).2]), Finset.sum_const]
  congr 1
  exact card_fib hK _ _ (fun q => by
    rw [Set.Finite.mem_toFinset]; show q.out * 1 ∈ K.K ↔ _; rw [mul_one])
    ε (fun q hq => by
      rw [mem_inverseSupportCosets, ← phi_pi h, hq]; exact (mem_Fs (heckeFunction_comp_inv h) ε).1 hε)

variable [NeZero N] {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {w : Pl k} {ψ : Spl B N w}

theorem transposeCorrespondence_eq_card_smul_hecke (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} {h : HFn K.K φ}
    (H : DeepLevelCorrespondences M φ h) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • (Th hW K₁ M (W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) i
        (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) i u)) : TowerCohomologyLimit T W i) =
      (finite_cosets_of_admissible H.le).toFinset.card • hk K.K (RR hW K₁) (fun g => φ g⁻¹) (Th hW K₁ M u : TowerCohomologyLimit T W i) := by
  set x : TowerCohomologyLimit T W i := (Th hW K₁ M u : TowerCohomologyLimit T W i)
  have hx : ∀ c ∈ K.K, RR hW K₁ c x = x := (mem_fix_iff hW K₁ K x).1 (Th hW K₁ M u).2
  have e1 : ∀ δ : HeckeSupportCosets φ h, (Th hW K₁ M (W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) i
        (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) i u)) : TowerCohomologyLimit T W i) =
      ∑ q ∈ (finite_cosets_of_admissible (H.adm δ.1 δ.2)).toFinset, RR hW K₁ q.out x :=
    fun δ => transposeCorrespondence_eq_sum_towerRep hW K₁ M (H.adm δ.1 δ.2) H.le (H.D δ) u
  simp_rw [e1]
  rw [hecke_apply_eq_sum_supportCosets _ (heckeFunction_comp_inv h)]
  exact transp H.adm H.le (fun y => RR hW K₁ y x)
    (fun y c hc => by rw [map_mul, Module.End.mul_apply, hx c hc])
end TwistedShimuraCohomology.TowerCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology
export _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology (adj_abs adj_sum bcMap_snd exists_eq_genericFibrePoint smoothProjective_baseChange)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : Inf k B N} {T : Tower C I}
  {l : ℕ} [Fact l.Prime] {W : Coh l} {i : ℕ} {E₀ : Fld} {K : TwistedSmallLevel T} {w : Pl k} {ψ : Spl B N w}

theorem coe_Th_sum (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) {ι : Type} [Fintype ι] (a : ι → ℤ)
    (y : ι → W.H (bc M.f (LocalizedIntegers.toQ w)) i) :
    (Th hW K₁ M (∑ δ, a δ • y δ) : TowerCohomologyLimit T W i) = ∑ δ, a δ • (Th hW K₁ M (y δ) : TowerCohomologyLimit T W i) := by
  rw [map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun δ _ => by rw [map_zsmul]; rfl

theorem eq_zero_of_card {V : Type} [AddCommGroup V] [Module ℚ_[l] V] {K₀ K : TwistedSmallLevel T}
    (hle : Adm T 1 K₀.K K.K) (x : V) (h : (finite_cosets_of_admissible hle).toFinset.card • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at h
  exact (smul_eq_zero.1 h).resolve_left (S1_ne hle)

theorem hecke_eq_zero_of_lt_middle_degree (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) (v : Over k w) (hl : (l : Zb) ∉ v.P)
    (hA : M.Aff) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K.K φ) (hK : M.Kills v φ) (hi : i < N - 1) (x : TowerCohomologyLimit T W i)
    (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) : hk K.K (RR hW K₁) φ x = 0 := by
  obtain ⟨H⟩ := nonempty_deepLevelCorrespondences M φ h
  obtain ⟨U, hU, hUo⟩ := hA v
  have hz := hW.conc k w v M.f (N - 1) U (HeckeSupportCosets φ h) (fun δ => (H.D δ).c) (fun δ => φ δ.1.out) M.sp hl hU
    (fun x z z' hxz hzU => by
      obtain ⟨x₀, rfl⟩ := exists_eq_genericFibrePoint M.pb x
      obtain ⟨p, rfl⟩ := T.pt_surj K.K K.sm x₀
      have hzp : z = M.red v p := (reduction_modelPoint_iff M v p z).1 hxz
      subst hzp
      rw [cnt_sum M v H p (· = z'), hK p (hUo p hzU) z', mul_zero]) i hi
  obtain ⟨u, hu⟩ := (Th hW K₁ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₁ M u : TowerCohomologyLimit T W i) := by rw [hu]
  have e := correspondence_eq_card_smul_hecke hW K₁ M H u
  rw [← hx', ← coe_Th_sum] at e
  have e0 : ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • W.op (H.D δ).c i u = 0 := by
    have := LinearMap.congr_fun hz u
    simpa [LinearMap.sum_apply] using this
  rw [e0, map_zero] at e
  exact eq_zero_of_card (l := l) H.le _ e.symm



set_option maxHeartbeats 1000000 in
theorem hecke_eq_zero_of_gt_middle_degree (hW : WeilCoh W) (K₁ : TwistedSmallLevel T) (M : Model T E₀ K.K ψ) (v : Over k w) (hl : (l : Zb) ∉ v.P)
    (hA : M.Aff) {φ : TwistedUnitarySimilitudeGroup B C → ℤ} (h : HFn K.K φ) (hK' : M.Kills v (fun g => φ g⁻¹))
    (hi : N - 1 < i) (hi2 : i ≤ 2 * (N - 1)) (x : TowerCohomologyLimit T W i)
    (hx : x ∈ subgroupFixedVectors K.K (RR hW K₁)) : hk K.K (RR hW K₁) φ x = 0 := by
  obtain ⟨H⟩ := nonempty_deepLevelCorrespondences M φ h
  obtain ⟨b, hb1, hb2⟩ := hW.pd (N - 1)
  have hf : SP (N - 1) (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) := smoothProjective_baseChange _ M.sp
  obtain ⟨j, hij⟩ : ∃ j, i + j = 2 * (N - 1) := ⟨2 * (N - 1) - i, by omega⟩
  have hj : j < N - 1 := by omega
  have hadj : ∀ (δ : HeckeSupportCosets φ h) (u : W.H (bc M.f (LocalizedIntegers.toQ w)) i) (y : W.H (bc M.f (LocalizedIntegers.toQ w)) j),
      b (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) i j (W.op (H.D δ).c i u) y =
      b (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) i j u
        (W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) j
          (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) j y)) := by
    intro δ u y
    have e : bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁ ≫ pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w)) =
        bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂ ≫ pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w)) := by
      rw [bcMap_snd, bcMap_snd]
    exact adj_abs b _ _ _ i j e (hb2 _ _ i j hf (H.D δ).fe1 hij).2 (hb2 _ _ i j hf (H.D δ).c.fe hij).1 u y
  have hT : ∀ y : W.H (bc M.f (LocalizedIntegers.toQ w)) j, ∑ δ : HeckeSupportCosets φ h, φ δ.1.out •
      W.tr (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₁ (H.D δ).c.h₁) j
        (W.pull (bcMap (LocalizedIntegers.toQ w) (H.D δ).c.c₂ (H.D δ).c.h₂) j y) = 0 := by
    intro y
    have e := transposeCorrespondence_eq_card_smul_hecke (i := j) hW K₁ M H y
    rw [hecke_eq_zero_of_lt_middle_degree hW K₁ M v hl hA (heckeFunction_comp_inv h) hK' hj _ (Th hW K₁ M y).2, smul_zero, ← coe_Th_sum] at e
    exact (Th hW K₁ M).injective (Subtype.ext (by rw [e, map_zero]; rfl))
  obtain ⟨u, hu⟩ := (Th hW K₁ M).surjective ⟨x, hx⟩
  have hx' : x = (Th hW K₁ M u : TowerCohomologyLimit T W i) := by rw [hu]
  have e0 : ∑ δ : HeckeSupportCosets φ h, φ δ.1.out • W.op (H.D δ).c i u = 0 := by
    refine hb1 _ i j hf hij _ fun y => ?_
    exact adj_sum (b (pullback.snd M.f (spectrumMap₂ (LocalizedIntegers.toQ w))) i j) (fun δ : HeckeSupportCosets φ h => φ δ.1.out)
      (fun δ => W.op (H.D δ).c i u) _ u y (fun δ => hadj δ u y) (hT y)
  have e := correspondence_eq_card_smul_hecke hW K₁ M H u
  rw [← hx', ← coe_Th_sum, e0, map_zero] at e
  exact eq_zero_of_card (l := l) H.le _ e.symm
end TwistedShimuraCohomology.TowerCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TowerCohomology
open _root_.UnitarySimilitudeShimura.ShimuraTowerCohomology hiding Adm HeckeCorrespondenceData F_pi HeckeSupportCosets₂ HeckeCorrespondenceFamily LevelCohomology₃ SmallLevel₂ InverseSupportCosets₂ RR towerRep_ofLevel₂ TowerRightTranslation₂ towerRightTranslation_ofLevel₂ S1_ne Sg finite_levelCosets_of_admissible Th ThK Th_apply Th_gal TowerCohomology₂ GeometricLevelVariety act_inj admissible_conjLevel₂ adm_conj adm_le adm_mem adm_mul adm_of_eq adm_one avg card_fib card_fibre cjL cnt_eq cnt_sum coe_Th_sum heckeAction_eq_zero_of_middleDegree_lt heckeAction_eq_zero_of_lt_middleDegree cont cris' dd cohomology_directedSystem eKM eq_invCoset_of_out_mul_out_mem eq_zero_of_card exists_deep exists_level_le_forall_conj_mem fT fd finIdx finite_cohomology_baseChange_model fix_range fwd gal_pull_levelTransition nonempty_heckeCorrespondenceFamily heckeFunction_comp_inv₂ heckeAction_apply_eq_sum_supportCosets correspondence_eq_card_smul_heckeAction transposeCorrespondence_eq_card_smul_heckeAction_inv heckeAction_mem_towerFixedVectors instIsDirectedOrderLv instPreorderLv lefschetz_alternating_trace_eventually genericFibrePoint_map_fst genericFibrePoint_map_snd mem_Fs mem_inverseSupportCosets_iff mem_S1 mem_map_conj_iff_inv_mul_mul_mem mem_fix_iff out_mul_invCoset_out_mem ofK ofLevel_transitionMap₂ ofLevel_mem_fixedVectors₂ ofLevel_injective₂ exists_eq_ofLevel₂ ofLevel_pull_transition_deeper ofLevel_pull_transition_eq₂ transposeCorrespondence_eq_sum_cosets op_formula out_smul heckeFunction_invCoset_out phi_pi phi_smul pi pi_mk pull_inj red_K red_genericFibrePoint_iff rho rho_comm rho_mul towerGaloisAction_ofLevel rho_one rho_stable levelSection₂ levelSection_act_of_mem₂ levelSection_eq_iff₂ levelSection_comp_structureMap₂ exists_eq_levelSection levelSection_comp_transition₂ smoothProjective_levelStructureMap tK towerTransition_comp levelTransition_comp_of_mul_eq levelTransition_congr finiteEtale_towerTransition towerTransition_eq_id_of_mem levelTransition_eq_transition_one_of_mem towerTransition_comp_structureMap isTopologicalGroup_unitarySimilitude top trAbs trK card_mul_trace_heckeAction_galois transp unr' yK

theorem stA : StA := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C I T l _ W hW hC ⟨K₀, hK₀⟩
  let L₀ : TwistedSmallLevel T := ⟨K₀, hK₀⟩
  refine ⟨{
    V := fun i => ModuleCat.of ℚ_[l] (TowerCohomologyLimit T W i)
    R := fun i => RR hW L₀
    ρ := fun i => rho hW
    hom := fun i => ⟨fun a ha b hb => rho_mul hW L₀ ha hb, rho_one hW L₀⟩
    comm := fun i g _ a => rho_comm hW L₀ g a
    fd := fun i K hK => TowerCohomology.fd hW L₀ ⟨K, hK⟩
    top := fun i hi => TowerCohomology.top hW L₀ hi
    cont := fun i K hK x hx u => TowerCohomology.cont hW L₀ ⟨K, hK⟩ x hx u
    unr := fun K w ψ M v hK hl i g hg x hx => unr' (K := ⟨K, hK⟩) hW L₀ M v hl hg x hx
    twistedLefschetz := fun K w ψ M v φ σ hK hl hφ hσ => eventually_lefschetz_trace_formula (K := ⟨K, hK⟩) hW L₀ M v hφ hl hσ
    conc := fun K w ψ M v φ hK hl hA hφ h1 h2 i hi x hx => by
      rcases lt_or_gt_of_ne hi with h | h
      · exact hecke_eq_zero_of_lt_middle_degree (K := ⟨K, hK⟩) hW L₀ M v hl hA hφ h1 h x hx
      · by_cases h3 : i ≤ 2 * (N - 1)
        · exact hecke_eq_zero_of_gt_middle_degree (K := ⟨K, hK⟩) hW L₀ M v hl hA hφ h2 h h3 x hx
        · have := TowerCohomology.top (N := N) hW (i := i) L₀ (not_le.1 h3)
          exact Subsingleton.elim _ _
    cris := fun K w ψ M v i n r hK hl hr hs => cris' (K := ⟨K, hK⟩) hW hC L₀ M v r hl hr hs }⟩
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
