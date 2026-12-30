import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Conjugation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder.WeierstrassPowerSums
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}
  {S' : F'.Lev} {ψ : F.G → ZMod p} {𝔰' : Ideal (S'.𝔸 O (n + 1))} {θ' Ξ' : S'.BoundedMeasures 𝔰'}

private theorem step_unram (hs : S.HasStep S' ψ) : UnramOutside F.G F'.G S.set :=
  fun w hw g hg => (hs.step.ker ⟨g, hg.2⟩).2 ((S.mem_homs_zmod.1 hs.mem).2.2 w hw _ hg.1)

private theorem selIdeal_rev {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] {ρ ρ' : MatRep F.G (Fin (n + 1)) R} (h : ρ.IsRep A S.set) (h' : ρ'.IsRep A S.set)
    (e : ∀ g, (ρ g).charpolyRev = (ρ' g).charpolyRev) : ρ.selmerDetIdeal A S.set (S.set \ E.P) = ρ'.selmerDetIdeal A S.set (S.set \ E.P) := by
  simpa using Selmer.selIdeal_prodRev (Selmer.balanced_xi F.le S.isLevel) h (fun _ : Unit => h') (by simp [e])

private theorem fst_prodMap (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R) (a : S'.Tor (n + 1) →ₜ* S.Tor (n + 1)) (b : S'.LevelClassGroup →ₜ* S.LevelClassGroup) :
    (y.pull (a.prodMap b)).fst = y.fst.pull a := by
  simp only [Pt.fst, Pt.pull_pull]; exact congrArg _ (ContinuousMonoidHom.ext fun t => Prod.ext rfl (map_one b))

open Polynomial in
private theorem exists_root_lift (z : R) (hz : ∑ i ∈ .range p, z ^ i = 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (ζ : Dˣ) (ι : D →+* R), IsPrimitiveRoot ζ p ∧ ι ζ = z := by
  have pr : p.Prime := Fact.out
  have dom := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible pr.pos).prime
  have : CharZero (AdjoinRoot (cyclotomic p ℤ)) :=
    (RingHom.charZero_iff (AdjoinRoot.of.injective_of_degree_ne_zero (degree_cyclotomic_pos p ℤ pr.pos).ne')).1 inferInstance
  have prim : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic p ℤ)) p := isRoot_cyclotomic_iff.1 (by simpa only [map_cyclotomic] using AdjoinRoot.isRoot_root (cyclotomic p ℤ))
  have e : (cyclotomic p ℤ).eval₂ (Int.castRingHom R) z = 0 := by simpa [cyclotomic_prime, eval₂_finset_sum] using hz
  exact ⟨_, _, dom, (prim.isUnit pr.ne_zero).unit, AdjoinRoot.lift _ z e, IsPrimitiveRoot.coe_units_iff.1 prim, AdjoinRoot.lift_root e⟩

variable [IsLocalRing R] [IsArtinianRing R] (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hC : Th.Carries S n) (hC' : Th.Carries S' n) (hs : S.HasStep S' ψ)
  (h' : IsSelmer Th Ξ') (hx : OnChain Th x) (ht : S.IsTransverse (S.ratios x.centre) ψ)
  (hx' : OnChain Th (x.pull (S'.toTor S _ hs.step.le))) (le' : (x.pull (S'.toTor S _ hs.step.le)).centre ≤ 𝔰')

include P₂ hC' h' hx ht hx' le' in
private theorem exists_upper {A Γ : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    {r : MatRep F.G (Fin (n + 1)) R} (hr : r.IsRep A S.set) (mt : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → Th.hecke x (F.prime w) = (r φ).charpolyRev)
    (z : Pt O Γ R) (π : S'.Tor (n + 1) × S'.LevelClassGroup →ₜ* Γ) (e : (z.pull π).fst = x.pull (S'.toTor S _ hs.step.le)) :
    letI := z.toAlgebra
    ∃ ρ : MatRep F'.G (Fin (n + 1)) R, ρ.IsRep (Iwasawa O Γ) S'.set ∧ Ideal.span {Ξ'.val S' (z.pull π)} = ρ.selmerDetIdeal (Iwasawa O Γ) S'.set (S'.set \ E.P) ∧
      ∀ g, (ρ g).charpolyRev = ((z.chr (π (1, S'.toCl g)) : R) • r (Fld.res hs.step.le g)).charpolyRev := by
  let _ := z.toAlgebra
  have : CA.IsCNL (Iwasawa O Γ) := {}
  obtain ⟨Q, ab, mt', fl, r', hr', re, tw⟩ := DeterminantLimits.exists_spec hC' h' z π _ rfl (e ▸ hx'.on) (e ▸ le')
  refine ⟨_, tw S' le_rfl (.id _) fun _ => rfl, h'.spec S' ⟨le_rfl, fun _ a b => (b a).elim⟩ _ (z.pull π) Q (e ▸ hx'.on) (e ▸ le') (DeterminantLimits.contOver_pull z π) fl ab _
    fun g => by simp [re], fun g => ?_⟩
  suffices (r' g).charpolyRev = (r (Fld.res hs.step.le g)).charpolyRev by simp [Amitsur.charpolyRev_smul, this]
  obtain ⟨q, o, -, -, nm, k, -⟩ := chebotarev (K := F.K) S.isLevel.1 (hs.step.le g.2) Set.countable_empty
  have hw : q.w ∉ S := by simpa using nm 1
  have cl := F'.G.isClosed_of_isOpen F'.K.isOpen
  have m : q.φ ∈ F'.G := by simpa using F'.G.mul_mem g.2 ((ramKer_le_iff S.isLevel.stable cl).2 (step_unram hs) k)
  have sp : q.w.Split F.G F'.G := o.isFrob.D_le cl (step_unram hs _ hw) m
  let φ : F'.G := ⟨q.φ, m⟩
  have a : r (Fld.res hs.step.le (g⁻¹ * φ)) = 1 := hr.ramKer S.isLevel.stable k
  have b : r' (g⁻¹ * φ) = 1 := hr'.ramKer S'.isLevel.stable (by
    rw [← hs.set_eq]; exact (ramKer_eq S.isLevel.stable hs.step.le (step_unram hs)).ge k)
  have := mt' q.w (fun h => hw (hs.set_eq.ge h)) φ ((sp.isFrob_iff hs.step.le).2 o.isFrob)
  rwa [e, (P₂.baseChange hs x hx.on ht _ rfl hx'.on.near.seed).2 _ hw sp, mt _ hw (Fld.res hs.step.le φ) o.isFrob, ← re, ← mul_inv_cancel_left g φ,
    map_mul (Fld.res _) g, map_mul r, map_mul r' g, a, b, mul_one, mul_one, eq_comm] at this

include P P₂ hC hC' h' hx ht hx' le'

theorem selmer_artin (h : IsSelmer Th Ξ) (le : x.centre ≤ 𝔰) (y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R) (hy : y.fst = x)
    (z : R) (η : S.LevelClassGroup →* Rˣ) (hz : ∑ i ∈ .range p, z ^ i = 0) (hη : ∀ g, (η (S.toCl g) : R) = z ^ (ψ g).val) :
    Associated (Ξ'.val S' (y.pull ((S'.toTor S _ hs.step.le).prodMap (Cl.map hs.step.le hs.set_eq.le))))
      (∏ i ∈ .range p, Ξ.val S (y.twist ((η ^ i).comp (.snd _ _)))) := by
  have pr : p.Prime := Fact.out
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) := {}
  let _ := y.toAlgebra
  have hon : Th.IsPointOfSheet y.fst := hy ▸ hx.on
  have hle : y.fst.centre ≤ 𝔰 := hy ▸ le
  obtain ⟨Q, ab, mt, fl, r, hr, re, tw⟩ := DeterminantLimits.exists_spec hC h y (.id _) y (Pt.pull_id y).symm hon hle
  obtain ⟨ρ, hρ, eρ⟩ : ∃ ρ : MatRep F.G (Fin (n + 1)) R, ρ.IsRep (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) S.set ∧ ∀ g, ρ g = (y.chr (1, S.toCl g) : R) • r g :=
    ⟨_, tw S le_rfl (.id _) fun _ => rfl, fun g => by simp⟩
  obtain ⟨ρ', h1, h2, h3⟩ := exists_upper P₂ hC' hs h' hx ht hx' le' hr (fun w a φ b => by rw [re, ← mt w a φ b, hy]) y
    ((S'.toTor S _ hs.step.le).prodMap (Cl.map hs.step.le hs.set_eq.le)) (by rw [fst_prodMap, hy])
  obtain ⟨D, _, _, ζ, ι, prim, hι⟩ := exists_root_lift z hz
  have hp : (p : R) ∈ maximalIdeal R := by rw [← map_natCast x]; exact hx.on.near.seed.eis_le p_mem_eis
  have z1 : residue R z = 1 := by
    have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero pr).2 ((residue_eq_zero_iff _).2 hp)
    apply frobenius_inj _ p
    rw [frobenius_def, ← map_pow, ← hι, ← map_pow, ← Units.val_pow_eq_pow_val, prim.pow_eq_one]; simp
  let χ : F.G →* Dˣ := .mk' (fun g => ζ ^ (ψ g).val) fun a b => by
    rw [hs.step.map_mul, ZMod.val_add, ← pow_eq_pow_mod _ prim.pow_eq_one, pow_add]
  have inj : Function.Injective fun i : Fin p => χ ^ i.1 := fun i k e => by
    obtain ⟨g, ne⟩ := Function.ne_iff.1 hs.step.ne_zero
    exact Fin.ext ((prim.pow_of_coprime _ (ZMod.val_coe_unit_coprime (.mk0 (ψ g) ne))).pow_inj i.2 k.2 (DFunLike.congr_fun e g))
  have key := Selmer.selIdeal_res_abelian (L := F'.K) F.odd (Selmer.balanced_xi F.le S.isLevel) hs.step.le (step_unram hs) hρ ι inj
    (fun i g m => by simp [χ, (hs.step.ker g).1 m]) ((Fintype.card_fin p).trans hs.step.relIndex.symm)
  have res : (ρ.res (show F'.G ≤ F.G from hs.step.le)).IsRep (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) S'.set := by
    rw [← hs.set_eq]
    exact { p_mem := hρ.p_mem, cont := fun i k => (hρ.cont i k).comp (Fld.res hs.step.le).continuous, unr := fun g m => hρ.unr (Fld.res hs.step.le g) m }
  have cl (g : F'.G) : Cl.map (K := F.G) hs.step.le hs.set_eq.le (S'.toCl g) = S.toCl (Fld.res hs.step.le g) := congrArg S.toCl (Subtype.ext (by simp [Fld.res]; try rfl))
  refine AdicCompletionLimits.associated_iff.2 (h2.trans ((selIdeal_rev h1 res fun g => (h3 g).trans (congrArg _ ?_)).trans ?_))
  · exact Eq.trans (by simp [cl]) (eρ (Fld.res hs.step.le g)).symm
  rw [← hs.set_eq, Finset.prod_range, ← Ideal.prod_span_singleton]
  refine key.trans (Finset.prod_congr rfl fun i _ => Eq.symm ?_)
  set u : S.Tor (n + 1) × S.LevelClassGroup →* Rˣ := (η ^ i.1).comp (.snd _ _) with hu
  have one (a) : (u a : R) - 1 ∈ maximalIdeal R := by
    obtain ⟨g, e⟩ : ∃ g, S.toCl g = a.2 := QuotientGroup.mk_surjective a.2
    rw [← residue_eq_zero_iff, map_sub, show (u a : R) = (η a.2 : R) ^ i.1 from rfl, ← e, hη, map_pow, map_pow, z1]; simp
  have sm : Pt.Small p u := ⟨maximalIdeal R, inferInstance, hp, one⟩
  have e : (y.twist u).fst = y.fst := (y.twist_pull _ sm).trans ((congrArg _ (MonoidHom.ext fun _ => by simp [hu])).trans (Pt.twist_one (p := p) _))
  refine h.spec S ⟨le_rfl, fun _ a b => (b a).elim⟩ _ (y.twist u) Q (by rwa [e]) (by rwa [e]) ⟨.id _, inferInstance, y.twist_sub_mem (p := p) one⟩ fl (by rwa [e]) _ fun g => ?_
  simp [y.chr_twist sm, eρ, re, smul_smul]
  simp [hu, χ, hι, hη, mul_comm]

theorem selmer_conj {s} (m : s ∈ F.G) (c : S'.ConjBy S' s) (y : Pt O (S'.Tor (n + 1) × S'.LevelClassGroup) R)
    (hy : y.fst = x.pull (S'.toTor S _ hs.step.le)) :
    Associated (Ξ'.val S' (y.pull (.prodMap (.id _) c.onCl))) (Ξ'.val S' y) := by
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1))) := {}
  have : CA.IsCNL (Iwasawa O (S'.Tor (n + 1) × S'.LevelClassGroup)) := {}
  have : CA.IsCNL R := {}
  choose a a0 a1 using hx.on.near.seed.exists_isT hx.large
  obtain ⟨Q, -, mt, -, fl⟩ := hC x hx.on hx.chain (fun j => a j.succ) fun j => ⟨a0 _, (a1 _).2 _ Fin.castSucc_lt_succ (hx.chain _ _ rfl)⟩
  obtain ⟨k, nil⟩ := DeterminantLimits.exists_nil hx.on.near.seed
  let _ := x.toAlgebra
  replace fl : IsFlagged S (S.𝔸 O (n + 1)) Q := fl (.id R) k nil
  have ex := exists_upper P₂ hC' hs h' hx ht hx' le' (DeterminantLimits.isRep_flaggedMatrixRep (PComplete.mem_maximalIdeal p _) fl) mt y
  generalize DeterminantLimits.flaggedMatrixRep fl = r at ex
  let _ := y.toAlgebra
  obtain ⟨ρ, h1, h2, h3⟩ := ex (.id _) (by rwa [Pt.pull_id])
  obtain ⟨ρ', k1, k2, k3⟩ := ex (.prodMap (.id _) c.onCl) (by rwa [fst_prodMap, Pt.pull_id])
  rw [Pt.pull_id] at h2
  have st {s} (m : s ∈ F.G) {w : Place p} : w ∈ E.P → s • w ∈ E.P := by
    rintro ⟨g, hg, rfl⟩; exact ⟨_, mul_mem (F.le m) hg, mul_smul _ _ _⟩
  refine AdicCompletionLimits.associated_iff.2 (k2.trans (Eq.trans ?_ ((Selmer.selIdeal_conj ρ s c.fld (S' := S'.set) (Z' := S'.set \ E.P) (S := S'.set) (Z := S'.set \ E.P) c.lev
    fun w => (c.lev w).and (not_congr ⟨fun h => by simpa using st (inv_mem m) h, st m⟩)).trans h2.symm)))
  refine selIdeal_rev k1 { p_mem := h1.p_mem, cont := fun i k => ?_, unr := ?_ } fun g => (k3 g).trans (Eq.trans ?_ (h3 (c.onG g)).symm)
  · exact (h1.cont i k).comp (show Continuous c.onG from .subtype_mk (show Continuous fun g : F'.G => s * g * s⁻¹ by fun_prop) _)
  · exact fun g ⟨w, a, b⟩ => h1.unr (c.onG g) ⟨s • w, (c.lev w).not.2 a, Place.conj_mem_I_smul.2 b⟩
  · rw [Amitsur.charpolyRev_smul, Amitsur.charpolyRev_smul, show Fld.res hs.step.le (c.onG g) = ⟨s, m⟩ * Fld.res hs.step.le g * ⟨s, m⟩⁻¹ from rfl, map_mul r,
      Amitsur.charpolyRev_mul_comm, ← map_mul r, inv_mul_cancel_left, ← c.onCl_toCl]; rfl

end ArtinAllFields.EisensteinLadder.WeierstrassPowerSums
