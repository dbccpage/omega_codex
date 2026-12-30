import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Layers
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Lifting
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Ample

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix
open TwistRankBound (Sp)

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions} {M B L : BundledLayer D}

theorem step_prime (st : Step D B.U L.U) : (L.U.toSubgroup.relIndex B.U).Prime := by
  rcases st.degree with ⟨a, b⟩ | h
  · rw [a, b, Fld.relIndex_Kω]; exact Nat.prime_two
  · rw [h]; exact hp.1

variable (M L χ) in
def IsLimit (G : Pair (Q × L.Gal) C.Ω) : Prop := ∃ (ψ : C.UnitValuedFunctions) (S : Sp C.Ω C.Ω) (P₀ P : Pair (Q × L.Gal) C.Ω),
  C.IsTwist L.U ψ ∧ General (rk D L.U) P₀ ∧ (∀ t, pminor (P₀ t) = L.poly Q ψ t) ∧ (∀ t, pminor (P t) = L.poly Q ψ t) ∧
    (diff P).rank ≤ rk D L.U ∧ (∀ t, S.M (P t) (G t)) ∧ ∀ N : BundledLayer D, M.U ≤ N.U → N.U ≤ L.U →
      C.Reg N.U ψ ∧ (∀ z, C.Through N.U ψ (N.pl Q z)) ∧ ∀ t J, S.R (N.poly Q ψ t J) (N.poly Q χ t J)

variable {G : Pair (Q × B.Gal) C.Ω}

theorem IsLimit.rank_le (h : IsLimit χ M B G) : (diff G).rank ≤ rk D B.U := by
  obtain ⟨ψ, S, P₀, P, -, -, -, -, r, m, -⟩ := h
  exact ((m false).sub (m true)).rank_le.trans r

theorem IsLimit.poly (h : IsLimit χ M B G) (le : M.U ≤ B.U) (t) : pminor (G t) = B.poly Q χ t := by
  obtain ⟨ψ, S, P₀, P, -, -, -, e, -, m, H⟩ := h
  exact funext fun J => ((m t).pminor J).unique ((H B le le_rfl).2.2 t J) (by rw [e])

theorem IsLimit.step (lim : IsLimit χ M B G) (irr : ∀ t, Irred (G t)) (st : Step D B.U L.U) (ML : M.U ≤ L.U)
    (h : L.Splits Q) (en : enough (rk D L.U) ≤ Q.card) :
    ∃ G', IsLimit χ M L G' ∧ ∀ t, Cover (G t) (G' t) (res (L := L) st.galois.le) := by
  have le : L.U ≤ B.U := st.galois.le
  have hB := h.mono le
  obtain ⟨ψ, S, P₀, P, tw, gen, e₀, e, r, m, H⟩ := lim
  obtain ⟨χ₀, n, pair⟩ := C.step_pair B.is L.is st hB.lines (fun z => h.split' (B.place_mem_primesUnderProbes z))
    (en.trans (card_le Q B)) (h.above le)
  have HB := H B (ML.trans le) le_rfl
  obtain ⟨ψ', tw', -, d, -⟩ := Ctx.exists_dominates (χ := fun b => cond b χ₀ ψ) B.is.isFld hB.lines
    (Bool.rec ⟨tw, HB.1.nondeg, HB.2.1⟩ ⟨n.twist, n.reg.nondeg, n.through⟩) PlaceDescent.bdd_empty (by simp) PlaceDescent.bdd_empty
  obtain ⟨P', g, gen', rg, hP⟩ := pair ψ' tw' (d true)
  replace d : C.Dominates _ _ ψ' ψ := d false
  have mem (N : BundledLayer D) (z) : N.pl Q z ∈ primesOf B.U (Set.range (B.pl Q)) :=
    (hB.exists_mem_prime_of_mem_primesUnderProbes (N.place_mem_primesUnderProbes z)).elim fun _ => PlaceDescent.mem_primesOf
  have : Finite {N : BundledLayer D // M.U ≤ N.U ∧ N.U ≤ B.U} := M.finite_ge.subset fun _ => And.left
  let σ := Σ N : {N : BundledLayer D // M.U ≤ N.U ∧ N.U ≤ B.U}, Bool × Finset (Q × N.1.Gal)
  obtain ⟨S₁, h₁⟩ : ∃ S₁ : Sp C.Ω C.Ω, ∀ s : σ, S₁.R (s.1.1.poly Q ψ' s.2.1 s.2.2) (s.1.1.poly Q ψ s.2.1 s.2.2) := by
    have := d.dom σ (·.1.1.U) (fun _ => 1) (·.2.1) fun s => s.1.1.pl Q '' s.2.2
    simp only [mul_one] at this
    exact Sp.of_spec ((this fun ⟨⟨N, a, b⟩, _, J⟩ => ⟨b, Ctx.isFin_one N.le_K, (H N a b).1, Set.toFinite _,
      Set.forall_mem_image.2 fun z _ => ⟨mem N z, (H N a b).2.1 z⟩⟩).spec C.inc)
  obtain ⟨P₁, S₂, eqv, m₂, h₂⟩ := lift_pair gen (P := P) (funext fun x => by simp only [polys, e, e₀]) r rg
    (fun x => by simpa only [polys, e, (hP _).2.2.2] using h₁ ⟨⟨B, ML.trans le, le_rfl⟩, x⟩) h₁
  obtain ⟨b, u, hu, rfl⟩ := exists_act eqv
  have cov (t) : Cover (g t) (P' t) (res le) := by
    refine ⟨res_surjective le, card_ker le ▸ step_prime st, ?_, fun q q' x y => ?_⟩
    · rintro ⟨δ, hδ⟩ q q' x y
      obtain ⟨k, rfl⟩ := L.toGal_surjective δ
      exact (hP t).1 k (B.toGal_eq_one.1 hδ) _ _ _ _ ((h.smul_mem _ _ _).2 rfl) ((h.smul_mem _ _ _).2 rfl)
    · rw [← sum_fibre, (hP t).2.1]; rfl
  obtain ⟨S₃, h₃⟩ := sp_comp S₂ S
  have data (N : BundledLayer D) (a b t J) : S₃.R (N.poly Q ψ' t J) (N.poly Q χ t J) :=
    h₃ (h₂ ⟨⟨N, a, b⟩, t, J⟩) ((H N a b).2.2 t J)
  have e' (t) : pminor (act b (u ∘ Prod.map id (res le)) (P' t)) = L.poly Q ψ' t :=
    (pminor_act (fun _ => hu _) _ _).trans (hP t).2.2.1
  obtain ⟨T, G', ext, hG⟩ := extend_cover (S := S₃) (a := L.poly Q χ) (fun t => (cov t).act b u)
    (fun t i j => h₃ (m₂ t i j) (m t i j)) irr fun t J => by rw [e']; exact data L ML le t J
  refine ⟨G', ⟨ψ', T, P', _, tw'.mono le, gen', fun t => (hP t).2.2.1, e', (rank_act ..).trans gen'.rank_le,
    fun t => (hG t).1, fun N a k => ?_⟩, fun t => (hG t).2.1⟩
  have HN := H N a (k.trans le)
  have := d.simple (k.trans le) HN.1 fun z => ⟨mem N z, HN.2.1 z⟩
  exact ⟨this.1, this.2.1, fun t J => ext (data N a (k.trans le) t J)⟩

end ArtinSoluble.G.Can.BundledLayer
