import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part48
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
theorem p0_ex (h : p0A T v D x) (cI : ∀ i q, cu S i q ∈ DistinguishedElements T v) {Y' π T' ι v' D' x'} (st : stD S T v D x Y' π T' ι v' D' x') :
    ∃ X A r ρ, p0B T v D x X A r ρ ∧ X.IsUnramifiedOrdinary ∧ ∀ U : OpenSubgroup X.F, ∀ m ∈ X.M U, ∃ (a : A) (y : T.KK), y ^ p ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) ∧ a.1 = p * D y / y ∧ r a = m := by
  obtain ⟨t, t1, t2⟩ := h.rt
  have ij : Function.Injective ι := ι.injective
  have ct : IsClosed (t.ker : Set Y.Q) := isClosed_singleton.preimage t1.1
  have kI : π.ker ≤ t.ker := st.k.le.trans (st_le ct fun i q => t2.ge (cI i q))
  have hI : G.AuxiliaryGroupSubset T' v' = π '' DistinguishedElements T v := inertia_quotient_eq_image h.na st.s st.rg st.eq (fun a => (st.hv a).symm) t2 ct kI
  have iI : ∀ d, π d ∈ G.AuxiliaryGroupSubset T' v' ↔ d ∈ DistinguishedElements T v := fun d => ⟨fun m => by
    rw [hI] at m
    obtain ⟨c, m, e⟩ := m
    have : c⁻¹ * d ∈ t.ker := kI (show π _ = 1 by rw [map_mul, map_inv, e, inv_mul_cancel])
    simpa using t2.le (mul_mem (t2.ge m) this), fun m => hI.ge ⟨d, m, rfl⟩⟩
  have na' : IsNonarchimedean v' := fun a b => by simpa only [← st.hv, map_add] using h.na (ι a) (ι b)
  have vc' : ∀ c : Qb p, v' (algebraMap _ _ c) = ‖c‖ := fun c => by rw [← st.hv, ι.commutes, h.vc]
  have xm' : x' ∈ fx (Qb p) T'.af ⊤ := (tower_mem_fixedField_top_iff T' _).2 (st.s.forall.2 fun d => ij (by rw [st.eq, st.hx, (tower_mem_fixedField_top_iff T _).1 h.xm]))
  have dx' : D' x' = 1 := ij (by rw [st.hD, st.hx, h.dx, map_one])
  obtain ⟨iso', lay', -⟩ := fr_head p Y' T' v' D' x' st.auxiliaryFullCondition na' vc' xm' dx' st.oy
  obtain ⟨X, A', r', ρ', hB⟩ := CurveTowers.S.p0_ex ⟨st.auxiliaryFullCondition, na', vc', xm', dx', iso', fun O o => (lay' O o).1⟩
  have ok := CurveTowers.S.standing_conditions_hold hB y_A1 y_A5 y_D1
  obtain ⟨A, e, e1⟩ : ∃ (A : Subring T.KK) (e : A' ≃+* A), ∀ b, (e b).1 = ι b.1 := ⟨_, A'.equivMapOfInjective ι.toRingHom ι.injective, fun _ => rfl⟩
  obtain ⟨r, r1⟩ : ∃ r : A →+* X.E, ∀ b, r (e b) = r' b := ⟨r'.comp e.symm.toRingHom, fun b => congrArg r' (e.symm_apply_apply b)⟩
  have mA : ∀ a, a ∈ A ↔ ∃ b : A', ι b.1 = a := fun a => ⟨fun m => (e.surjective ⟨a, m⟩).imp fun b k => (e1 b).symm.trans (congrArg Subtype.val k), fun ⟨b, k⟩ => k ▸ e1 b ▸ (e b).2⟩
  refine ⟨X, A, r, ρ'.comp π, ⟨h, fun a => (mA a).trans ⟨?_, fun ⟨l, f⟩ => ?_⟩, e.surjective.forall.2 fun b => by rw [r1, hB.ker, e1, st.hv], hB.c.comp st.c, hB.s.comp st.s,
    Set.ext fun d => (Set.ext_iff.1 hB.k (π d)).trans (iI d), fun d => e.surjective.forall₂.2 fun b b' k => ?_, fun z => (hB.con z).trans ⟨fun ⟨a, c, i, j⟩ => ⟨e a, c, by rw [e1, i, ι.commutes], (r1 a).trans j⟩, fun ⟨a, c, i, j⟩ => ?_⟩,
    fun z => let ⟨b, k⟩ := hB.rs z; ⟨e b, (r1 b).trans k⟩, fun d a m => ?_, e.surjective.forall₂.2 fun b b' k => ?_, e.surjective.forall.2 fun b k => (r1 b).trans (hB.xx b (ij (by rw [← e1, k, st.hx])))⟩, ok, fun U m k => ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(st.hv _).trans_le ((hB.mem b).1 b.2).1, fun d m => by rw [← st.eq, ((hB.mem b).1 b.2).2 _ ((iI d).2 m)]⟩
  · obtain ⟨b, rfl⟩ := st.rg.ge ((tower_mem_fixedField_iff T _ _).2 fun d m => f d (t2.le (kI m)))
    exact ⟨⟨b, (hB.mem b).2 ⟨(st.hv b).ge.trans l, st.s.forall.2 fun d m => ij ((st.eq d b).trans (f d ((iI d).1 m)))⟩⟩, rfl⟩
  · rw [r1, r1]
    exact hB.eqv (π d) b b' (ij (by rw [st.eq, ← e1, ← e1]; exact k))
  · obtain ⟨a, rfl⟩ := e.surjective a
    exact ⟨a, c, ij (by rw [← e1, i, ι.commutes]), (r1 a).symm.trans j⟩
  · obtain ⟨b, rfl⟩ := (mA a).1 m
    exact (mA _).2 ⟨⟨_, hB.act (π d) b b.2⟩, st.eq d b⟩
  · rw [r1, r1]
    exact hB.der b b' (ij (by rw [st.hD, ← e1, ← e1]; exact k))
  · have pa := fun W w => ((CurveTowers.S.p1_holds p X U hp.out ok).1 W w).1
    obtain ⟨a, y, y1, y2, y3⟩ := CurveTowers.S.p0_M2 hB discs_statement_holds y_A1 y_D1 logarithmicFormsLemma_holds pa U (lay' (U.comap ρ' hB.c) (CurveTowers.S.p0_in hB _)).2 k
    have y4 : ι (y ^ p) ∈ (fx (Qb p) T'.af (U.toSubgroup.comap ρ')).map ι := ⟨_, y1, rfl⟩
    rw [map_fixedField_eq_fixedField_comap₂ st.s st.rg st.eq, map_pow, Subgroup.comap_comap] at y4
    exact ⟨e a, ι y, y4, by rw [e1, y2, map_div₀, map_mul, map_natCast, st.hD], (r1 a).trans y3⟩
end ProPGrothendieck.CurveTowers.W
