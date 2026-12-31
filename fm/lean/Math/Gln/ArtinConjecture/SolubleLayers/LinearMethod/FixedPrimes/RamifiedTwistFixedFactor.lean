import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.DescentAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedIdealMembership
namespace ArtinSoluble.L.Fix.FixedPrimeDescent
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' T T' 𝒪 : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [IsDomain Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
  [CommRing T] [IsLocalRing T] [CharZero T] [Algebra T Λ] [Module.Flat T Λ] [IsLocalHom (algebraMap T Λ)] [CommRing T'] [Algebra T' Λ']
  [CommRing 𝒪] [Algebra T 𝒪] {f : ℕ} {Z : Set (Place p)} {γ : D.GK}

set_option maxHeartbeats 800000 in
theorem ord_le (C : Cyclic D D' f Z γ) (hγ : D.IsNontrivialInGamma γ) {π : D.GK →* Ups f} (hπ : ∀ g : D.GK, (g : 𝔾 p) ∈ D'.K → π g = 1)
    (πγ : π γ = .ofAdd 1) {Θ' : ∀ T : Lev D'.K, 𝔸 B Λ' T} {H' : Place p → Λ'[X]} (hΘ' : NormRel D' Θ' H' 1) {ρ' : Det D'.GK (ZMod p) T'}
    (tie : KolyvaginClassOrigin D' Θ' H' (ρ'.map (algebraMap _ _)) ⟨γ ^ f, C.pow_mem γ.2⟩) {b : Λ' →+* Λ} [IsLocalHom b] {b₀ : T' →+* T}
    (hb : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (b₀ a)) (H : Place p → T[X])
    (t : Twisted D C.le π Z Θ' H' b fun w => (H w).map (algebraMap T Λ)) (ν : Ups f →* Λˣ) (η η₀ η₁ : Ups f →* Tˣ)
    (hν : ∀ x, (ν x : Λ) = algebraMap T Λ (η x)) (ne : η * η₀ ≠ η₁)
    {S : Lev D.K} (hS : D.IsGoodModulus S.S) {z : Place p} (hz : z ∈ Z) {φ : D.GK} (hφ : z.IsFrob D.K φ) (φK : ↑φ ∈ D'.K) (α : Arc B D S φ γ)
    (hfin : α.ord Λ (atChar S (.id Λ) ν (t.Θ S)) ≠ ⊤)
    {E : Λ[X]} (hE : ∀ T : Lev D.K, D.IsGoodModulus T.S → at' B T φ E ∣ atChar T (.id Λ) ν (t.Θ T))
    {𝔭 : Ideal T} [𝔭.IsPrime] (hp : (p : T) ∈ 𝔭) (hat : IsHat 𝔭 𝒪) {r : MatRep D.GK (ZMod p) 𝒪} (hr : r.IsRep T (D.pR ∪ Z))
    (det : ∀ g : D'.GK, (r ⟨g, C.le g.2⟩).charpolyRev = (ρ'.poly g).map ((algebraMap T 𝒪).comp b₀))
    (lev : ∀ g h : D'.GK, (h : 𝔾 p) ∈ D'.levelKer D'.pR → ρ'.poly (g * h) = ρ'.poly g) (irr : ρ'.IrreducibleAt ⊤ (𝔭.comap b₀))
    (root : (r γ).charpolyRev.eval (algebraMap T 𝒪 (η₀ (.ofAdd 1))) = 0)
    (simple : b₀ ((derivative (ρ'.poly ⟨γ ^ f, C.pow_mem γ.2⟩)).eval 1) ∉ 𝔭)
    {𝒞 : Set (Marked p)} (thick : Thick D.K (ramKer D.K (D.pR ∪ Z)) 𝒞)
    (h𝒞 : ∀ q ∈ 𝒞, Like D.K (D.pR ∪ Z) S.S γ q ∧ (H q.w).eval (η₁ (.ofAdd 1) : T) = 0)
    (pw : ∀ q ∈ 𝒞, HasPowerRoots f (H q.w) ((ρ'.poly ⟨γ ^ f, C.pow_mem γ.2⟩).map b₀))
    {τ : D.GK} (τI : ↑τ ∈ z.I) (πτ : π τ = .ofAdd 1) (unr : ∀ g : D.GK, ↑g ∈ z.I → r g = 1)
    (sep : ∀ (k : Type) [Field k] (j : T' →+* k), RingHom.ker j = 𝔭.comap b₀ → ((ρ'.poly ⟨φ, φK⟩).map j).Separable) :
    α.ord Λ (at' B S φ E) + α.ord Λ (at' B S φ ((ρ'.poly ⟨φ, φK⟩).map ((algebraMap T Λ).comp b₀))) ≤
      α.ord Λ (atChar S (.id Λ) ν (t.Θ S)) := by
  have : NeZero f := ⟨C.ne_zero⟩
  obtain ⟨n, hn⟩ := C.pow
  have : Module.FaithfullyFlat T Λ := .of_flat_of_isLocalHom
  have reg {x : T} (h : x ≠ 0) : algebraMap T Λ x ∈ nonZeroDivisors Λ :=
    mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective T Λ)).2 h)
  have uf (χ : Ups f →* Tˣ) : (χ (.ofAdd 1) : T) ^ f = 1 := congrArg Units.val (char_pow χ _)
  have ζf : algebraMap T Λ ((η₁ / η) (.ofAdd 1)) ^ f = 1 := by rw [← map_pow, uf, map_one]
  obtain ⟨θ, hθ⟩ := hE S hS
  obtain ⟨d, hd⟩ := α.disc Λ _ n (by rw [← hn]; exact ζf)
  obtain ⟨𝔓, _, ov⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := Λ) 𝔭
  rw [hθ, AddValuation.map_mul]
  refine add_le_add le_rfl ?_
  rw [← d.v_x, ← d.v_x]
  refine d.v_le 𝔓 (by
    rw [d.v_x]; exact d.ord_poly_ne_top fun h => by simpa [ρ'.coeff_zero] using congrArg (coeff · 0) h) fun 𝔮 _ h𝔮 => ?_
  obtain ⟨R, _, _, _, _, G, _, hG, desc⟩ := hat.ring d.C ((algebraMap Λ _).comp (algebraMap T Λ)) 𝔮
    (by rw [← Ideal.comap_comap, h𝔮]; exact ov.over.symm)
  let _ : Algebra Λ R := ((algebraMap d.C R).comp (algebraMap Λ _)).toAlgebra
  have : IsScalarTower Λ d.C R := .of_algebraMap_eq' rfl
  let _ : Algebra T R := ((algebraMap Λ R).comp (algebraMap T _)).toAlgebra
  have : IsScalarTower T Λ R := .of_algebraMap_eq' rfl
  replace hG (a) : G (algebraMap T 𝒪 a) = algebraMap T R a := hG a
  have tw (a) : algebraMap Λ R (algebraMap T Λ a) = algebraMap T R a := rfl
  have un (a) : IsUnit (algebraMap T R a) ↔ a ∉ 𝔭 := by rw [← hG, isUnit_map_iff G, hat.unit]
  have cm : (maximalIdeal R).comap ((algebraMap T R).comp b₀) = 𝔭.comap b₀ := Ideal.ext fun a => (un _).not_left
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = η * η₀ / η₁ := ⟨_, rfl⟩
  obtain ⟨s, hs, es⟩ : ∃ s : MatRep D.GK (ZMod p) R, s.IsRep Λ (D.pR ∪ Z) ∧ ∀ g, s g = algebraMap T R (ψ (π g)) • (r g).map G := by
    have : IsLocallyConstant π := (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun x : D.GK => ((g⁻¹ * x : D.GK) : 𝔾 p)) ⁻¹' D'.K,
      D'.K.isOpen.preimage (by fun_prop), by simp, fun x hx => by rw [← mul_inv_cancel_left g x, map_mul, hπ _ hx, mul_one]⟩
    exact ⟨_, ((hr.map ⟨G, hG⟩).extend Λ).twist (χ := ((Units.map (algebraMap T R).toMonoidHom).comp ψ).comp π)
      (.of_isLocallyConstant (this.comp fun x => algebraMap T R (ψ x))) fun g ⟨w, a, c⟩ => by
        rw [MonoidHom.comp_apply, hπ g (C.unr w (fun h => a (.inr h)) ⟨c, g.2⟩), map_one], fun _ => rfl⟩
  have ds (g : D'.GK) : (s ⟨g, C.le g.2⟩).charpolyRev = (ρ'.poly g).map ((algebraMap T R).comp b₀) := by
    rw [es, hπ _ g.2, map_one, Units.val_one, map_one, one_smul, Amitsur.charpolyRev_map, det, Polynomial.map_map]
    congr 1; exact RingHom.ext fun _ => hG _
  have ρs : ρ'.map ((algebraMap T R).comp b₀) = .of (s.res (L := D'.K.toSubgroup) C.le) := Det.ext (funext fun g => (ds g).symm)
  have is : (Det.of (s.res (L := D'.K.toSubgroup) C.le)).Irreducible := by rwa [← ρs, Det.irreducible_iff, Det.irreducibleAt_map, cm]
  have rs : (s γ).charpolyRev.eval (algebraMap T R ((η₁ / η) (.ofAdd 1))) = 0 := by
    rw [es, Amitsur.charpolyRev_smul, eval_comp, eval_C_mul, eval_X, ← map_mul, πγ, ← Units.val_mul,
      show ψ (.ofAdd 1) * (η₁ / η) (.ofAdd 1) = η₀ (.ofAdd 1) by simp [hψ], ← hG, Amitsur.charpolyRev_map, eval_map_apply, root, map_zero]
  have key := t.mem C hγ hπ hΘ' tie (.id Λ) ν (map_natCast (algebraMap T Λ) p ▸ reg (NeZero.ne (p : T))) hS hz hφ α hfin d hd hE hθ (R := R)
    (fun h => (un p).1 (by rwa [map_natCast]) hp) hs ⟨hs.p_mem, (hs.res _).cont, ?unr⟩ ?det is.span_eq_top rs ?simple thick ?lines
    (reg (x := ψ (.ofAdd 1) - 1) ?ne) ⟨τ, τI, ?tau⟩ ?inert ?sep ζf
  case unr =>
    rintro g ⟨w, a, c⟩
    refine is.ext fun x => ?_
    rw [← map_mul, mul_one, ← Det.trace_of, ← Det.trace_of, ← ρs, Det.trace, Det.trace, Det.map_poly, Det.map_poly, lev]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (I_le_ramKer _ (by rwa [ArtinSoluble.R.Setting.pR, C.R]) ⟨c, g.2⟩))
  case det =>
    rw [← ρs, Det.map_map]
    exact congrArg _ (RingHom.ext fun a => congrArg (algebraMap Λ R) (hb a))
  case simple =>
    by_contra h
    refine (HasPowerRoots.mat (f := f) (s γ)).simple (by rw [← map_pow, uf, map_one]) rs (maximalIdeal R) h ?_
    rw [← map_pow, show (s (γ ^ f)).charpolyRev = _ from ds ⟨_, C.pow_mem γ.2⟩, derivative_map, eval_one_map]
    exact (un _).2 simple
  case lines =>
    intro q hq
    rw [πγ, hν, ← map_mul, ← Units.val_mul, MonoidHom.div_apply, mul_div_cancel, map_id, derivative_map, eval_map_apply, eval_map_apply, tw, un]
    refine ⟨(h𝒞 q hq).1, by rw [(h𝒞 q hq).2, map_zero], fun h => simple ?_⟩
    simpa only [derivative_map, eval_one_map] using (pw q hq).simple (uf _) (h𝒞 q hq).2 𝔭 h
  case ne =>
    refine fun h => ne (char_ext ?_)
    rwa [sub_eq_zero, Units.val_eq_one, hψ, MonoidHom.div_apply, div_eq_one] at h
  case tau => simp [es, πτ, unr τ τI, tw]
  case inert => exact fun g hg => (gen_pow (π g)).imp fun k e => by simp [es, e, unr g hg, tw]
  case sep =>
    rw [ds ⟨φ, φK⟩, Polynomial.map_map]
    exact sep _ _ (by rw [← RingHom.comap_ker, ker_residue, cm])
  refine desc _ _ (Ideal.span_le.2 (Set.pair_subset ?_ ?_) key)
  · refine Ideal.mem_map_of_mem (algebraMap d.C R) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (ov.over.le ?_)))
    have : CharP (T ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rwa [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem])
    refine Ideal.Quotient.eq.1 (iterateFrobenius_inj _ p n ?_)
    rw [iterateFrobenius_def, ← hn, ← map_pow, uf]; simp
  · rw [ds ⟨φ, φK⟩]
    refine Set.mem_of_eq_of_mem ?_ (Ideal.mem_map_of_mem (algebraMap d.C R) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rw [at', ← aeval_algHom_apply, ← aeval_algebraMap_apply, ← eval_map_algebraMap, Polynomial.map_map]
    rfl

end ArtinSoluble.L.Fix.FixedPrimeDescent
