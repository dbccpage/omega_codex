import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.Step
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

namespace View
open CrossingDeformations
variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (H : Imports F Th n)
include H

theorem triple_eq (𝒱 : View (Th := Th) T (Fin.last n) 𝒜 z.ker) {γ : T.U₀ → 𝒱.e.X} (h : 𝒱.fam.IsTriple 𝒱.e.ψ (𝒱.e.ρ ∘ γ)) :
    ∃ c : 𝒱.Cˣ, ∀ a : T.U₀, 𝒱.k (γ a) = c * (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a := by
  have t0 : 𝒱.c.comp 𝒱.f (𝒜.P.t (.last n)) = 0 := (congrArg 𝒱.c (ContinuationLifting.t_last 𝒱)).trans (map_zero _)
  have le : 𝒱.σ.I ⊔ 𝒱.σ.subsequentParameterIdeal ≤ RingHom.ker 𝒱.σ.π := by
    rw [𝒱.σ.ker, Spot.I, Spot.subsequentParameterIdeal, ← Ideal.map_sup]
    exact le_sup_of_le_left <| le_sup_of_le_right <| Ideal.map_mono <| le_sup_of_le_right <|
      sup_le (le_iSup₂_of_le (Fin.last n).succ le_rfl le_rfl) (biSup_mono fun _ => le_of_lt)
  obtain ⟨g, hg⟩ : ∃ g : 𝒱.e.D →+* _, ∀ x, g (𝒱.e.ρ x) = 𝒱.k x := by
    refine ⟨𝒱.e.ρ.liftOfSurjective 𝒱.e.onto ⟨𝒱.k, ?_⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
    rw [𝒱.e.ker, Ideal.map_le_iff_le_comap]
    intro x m
    simpa [show Set.Ici (Fin.last n) = {.last n} from Set.Ici_top, ContinuationLifting.t_last] using 𝒱.comm x 0 (by rw [RingHom.mem_ker.1 (le m), map_zero, map_zero])
  have : IsLocalHom g := ⟨𝒱.e.onto.forall.2 fun x u => (𝒱.k_local.1 _ (by rwa [hg] at u)).map _⟩
  have eq : gen 𝒱 = (𝒱.σ.δ.map 𝒱.σ.π).map (g.comp 𝒱.e.ψ) := RingHom.ext fun _ => (hg _).symm.trans (congrArg g (𝒱.e.comm _))
  have pt := InitialPoints₂.locPt 𝒜 𝒱.le
  have ab := above_gen 𝒱
  have sep := sep_gen 𝒱
  have ch := chain_gen 𝒱
  obtain ⟨a, m, isT⟩ := Sheet.exists_isT 𝒱.fam.hypU ch.seed (Fin.last n).succ
  obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit _).1 <|
    (pt.torus_last 𝒱.σ.deep 𝒱.sends.torus ab.t_mem 𝒱.sends.order m.1 fun w d => .inr (sep w w.2 d)).2.trans_ne <|
    (InitialPoints₂.isT_iff 𝒱.sends 𝒱.le (𝒱.ready.toOk.mono 𝒱.le 𝒱.σ.deep) ch.seed.seed ch.chain _ m.1).1 isT
  obtain ⟨B, _, _, f, k, x, inj, _, lx, ek, ex⟩ := CrossingDeformations.exists_factor pt 𝒱.sends.torus
  have eP : 𝒜.P.map (𝒱.c.comp 𝒱.f) = (𝒜.P.map k).map f := by rw [← ek]; rfl
  have good := 𝒱.e.good H.one
  rw [← maximalIdeal_comap g, Ideal.comap_comap] at good
  replace ch := chain_head 𝒱
  rw [← (gen 𝒱).pull_id, ← show head T (n + 2) (n + 2) = .id _ from ContinuousMonoidHom.ext fun t => funext fun i => dif_pos i.2] at ab
  rw [eq] at ch ab
  rw [eP] at ab sep hu ⊢
  rw [← ek] at t0
  have cr (a' : T.U₀) : 𝒱.k (γ ⟨a, m⟩) * ((𝒜.P.map k).map f).lastTriple T a' = 𝒱.k (γ a') * u := by
    rw [hu, ← hg, ← hg]
    exact CrossingDeformations.cross H (h.map g) good ch lx (ex.trans eq) (Q := 𝒜.P.map k) (pt.map k) (inj (t0.trans f.map_zero.symm)) ab sep ⟨a, m⟩ a'
  obtain ⟨a', un⟩ := h.1
  obtain ⟨w, hw⟩ := isUnit_of_dvd_unit ⟨_, (cr a').symm⟩ (IsUnit.mul (by rw [← hg]; exact un.map g) u.isUnit)
  exact ⟨u⁻¹ * w, fun a' => by rw [Units.val_mul, mul_assoc, hw, cr, mul_comm, Units.mul_inv_cancel_right]⟩

omit H in
theorem t_mem_of_image (𝒱 : View (Th := Th) S j 𝒜 z.ker) {V a c} (sp : (z.comap 𝒜.ι).Special V a c) {y} (le : 𝒱.𝔱 ≤ y) (i : Fin j)
    (h : 𝒱.fam.f (algebraMap _ _ (𝒱.fam.P.t i)) ∈ 𝒱.image y) : 𝒱.f (𝒜.P.t (i.castLE j.2.le)) ∈ y := by
  obtain ⟨o⟩ := nonempty_omega 𝒱
  exact (o.mem_map le).1 (Ideal.mem_of_dvd _ (o.t_dvd sp i) ((o.image_eq le).le h))

theorem crossing (𝒱 : View (Th := Th) S j 𝒜 z.ker) {v : S.primes} {i} (deep : Deep v.1) (sp : (z.comap 𝒜.ι).Special {v.1} i j.succ)
    (turns : (z.comap 𝒜.ι).Turns v i j.succ) (jordan : (z.comap 𝒜.ι).pt.Jordan v i) {y : Ideal 𝒱.W} [y.IsPrime] (le : 𝒱.𝔱 ≤ y)
    (height : (y.map (Ideal.Quotient.mk 𝒱.𝔱)).height ≤ 1) (coll : 𝒱.σ.coll v i ≤ (𝒱.image y).comap 𝒱.σ.π) :
    ∃ Y, 𝒱.σ.Crossing v i (𝒱.image y) Y ∧ ∀ a : S.U₀, S.proj v a = 1 → (z.comap 𝒜.ι).pt.tripleAt S j a ≠ 0 →
      ∃ c ∉ 𝒱.image y, ∃ c' ∉ 𝒱.image y, c * 𝒱.σ.eis.dL a - c' * Y ∈ Ideal.span {(p : 𝒱.σ.Λ), 𝒱.σ.eis.L} := by
  obtain ⟨o⟩ := nonempty_omega 𝒱
  have d : ContinuationLifting.Div 𝒱.𝔱 y := ⟨‹_›, le, height⟩
  have hU := 𝒱.fam.hypU
  have nle : ¬ y ≤ 𝒜.AugmentationIdealModP.map 𝒱.f := fun l => ContinuationLifting.not_coll_seed 𝒱.e sp.lt <| coll.trans <| Ideal.comap_mono <|
    (Ideal.comap_mono (Ideal.map_mono l)).trans (𝒱.𝔢_le H).2.2.le
  have off := o.off sp d nle
  have := Ideal.map_isPrime_of_surjective o.onto (o.ker.trans_le le)
  rw [o.image_eq le] at coll off ⊢
  have φ := frob_mem v.1
  have τ := tau_mem deep.not_wild
  have D {g} := der_gap 𝒱.σ (v := v) (g := g) sp.lt
  have triv {a : S.U₀} (h : ∀ g ∈ Dec v.1, S.kummerClass a g = 0) := And.intro ((D φ a).1 (h _ φ)) ((D τ a).1 (h _ τ))
  have triv' {a : S.U₀} (h : S.proj v a = 1) := triv (a := a) ((BaseChange₃.van_kummerClass_iff_of_hypU hU a.2.1 v).2 ⟨1, by simp [h]⟩)
  obtain ⟨a, -, aφ⟩ := exists_twist deep hU sp.l1 0 1
  obtain ⟨c, cτ, cφ⟩ := exists_twist deep hU sp.l1 1 0
  have mem {g} (m : g ∈ Dec v.1) : gap 𝒱.σ v i g ∈ (y.map o.q).comap o.h := ContinuationLifting.coll_le.1 coll g m
  obtain ⟨pr, np⟩ := prime_pair 𝒱.σ.eis 𝒱.fam.smooth (le_maximalIdeal_of_isPrime _ (mem φ)) (le_maximalIdeal_of_isPrime _ (mem τ))
    ((D φ a).2 aφ) ((D φ c).1 cφ) ((D τ c).2 cτ)
  obtain ⟨mL, mL'⟩ := L_mem deep 𝒱.fam sp.lt pr np (coll_eq _ deep).le
  obtain ⟨ne, A, a₁, a₂, h₁, h₂, B⟩ := o.turns deep sp.lt turns
  obtain ⟨z₁, z₂⟩ : 𝒱.e.ψ 𝒱.σ.eis.L = 0 ∧ 𝒱.e.ψ 𝒱.σ.eis.L' = 0 := by
    obtain ⟨g, h, -⟩ := 𝒱.e.flat H.one
    constructor <;> rw [← h, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp)), map_zero]
  have zero {x} (h : 𝒱.e.ψ x = 0) : o.h x = 0 := o.inj (by rw [← RingHom.comp_apply, ← o.gψ]; simp [h])
  obtain ⟨γ, tr⟩ := 𝒱.fam.exists_triple (ψ := 𝒱.e.ψ) (by simp [Eis.plus, Eis.L₁, Ideal.span_le, Set.insert_subset_iff, z₁, z₂]) (𝒱.e.good H.one)
  obtain ⟨u, m, one, nz⟩ := sp.unit j
  lift u to S.U₀ using m
  replace one := one v (by simp)
  obtain ⟨r, hr⟩ : o.h (gap 𝒱.σ v i (frob v.1)) ∣ o.h (𝒱.σ.eis.dL u) := by
    obtain ⟨x, w, e⟩ := Ideal.mem_span_pair.1 mL
    obtain ⟨⟨_, a⟩, _, c⟩ := triv' one
    obtain ⟨s, hs⟩ := o.gap_dvd (i := i) deep
    simp [Eis.dL, ← e, a, c, o.p_zero, hs, mul_assoc, ← mul_add]
  obtain ⟨a₀, h₀⟩ := o.exists_dL_notMem_collision deep H sp jordan (ContinuationLifting.χ_eq 𝒱 H sp.le (coll.trans (le_maximalIdeal_of_isPrime _)) _ φ) tr one
    (hr ▸ (A u one nz r hr).mul_right_dvd.2 dvd_rfl) (y := y.map o.q) fun l m => nle (ContinuationLifting.le_of_t_mem 𝒱 d l ((o.mem_map le).1 m))
  obtain ⟨co, un⟩ := crossing_alg 𝒱.σ.eis o.h o.p_zero 𝒱.fam.smooth mL mL' (zero z₁) (zero z₂) ne (mem φ) (o.gap_dvd deep)
    ((D φ a).2 aφ) ((D φ c).1 cφ) ((D τ c).2 cτ) h₀ (triv h₁) (triv h₂) B
  refine ⟨_, ⟨off, ⟨a₀, h₀⟩, ?_, Ideal.map_le_iff_le_comap.2 coll, co⟩, fun a one nz => un a (triv' one) (A a one nz)⟩
  rw [coll_eq _ deep, Ideal.span_le]
  exact Set.insert_subset mL (Set.pair_subset mL' (Ideal.subset_span (.inl rfl)))

end View

end ArtinAllFields.EisensteinContinuation₃
