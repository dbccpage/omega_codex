import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.CoefficientDirectSum
open CategoryTheory Function Topology ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R]
  {S : Set (Pl K)} {𝔅 : Set (GA K N × H × R)} {Hs : Subgroup (GA K N)} {P : Rep.{0} R H → Prop}

structure IsRel (S : Set (Pl K)) (𝔅 : Set (GA K N × H × R)) (Hs : Subgroup (GA K N)) (P : Rep.{0} R H → Prop) : Prop where
  cl : IsClosed (Hs : Set (GA K N))
  off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅
  ex : ∀ b ∈ Hs, ∃ x, (b, x) ∈ 𝔅
  rep : ∀ V, P V → ∃ A : Representation R Hs V, (∀ w, IsLocallyConstant (A · w)) ∧
    ∀ b ∈ 𝔅, ∃ m, ∀ w, b.2.2 • V.ρ b.2.1 w = A ⟨b.1, m⟩ w
  trans : ∃ (C : Set (GA K N)) (l : GA K N → Hs), IsCompact C ∧ Continuous l ∧ (∀ a, a * (l a).1 ∈ C) ∧
    ∀ a (h : Hs), h * l (a * h.1) = l a

theorem IsRel.exists_copies (r : IsRel S 𝔅 Hs P) (Z₀ Z : Set (GA K N)) :
    ∃ (ι : Type) (θ : ∀ V, P V → (ι →₀ V) →ₗ[R] GA K N → V),
      (∀ (V : Rep.{0} R H) (h : P V) w, θ V h w ∈ coef S (cong p K N) (indSub 𝔅 V) ∧ θ V h w ∈ ArtinAllFields.Ch.vanish R V Z₀) ∧
      (∀ (V : Rep.{0} R H) (h : P V) w, θ V h w ∈ ArtinAllFields.Ch.vanish R V Z → w = 0) ∧
      (∀ (V : Rep.{0} R H) (h : P V), ∀ F ∈ coef S (cong p K N) (indSub 𝔅 V), F ∈ ArtinAllFields.Ch.vanish R V Z₀ → ∃ w, F - θ V h w ∈ ArtinAllFields.Ch.vanish R V Z) ∧
      ∀ (V V' : Rep.{0} R H) (h : P V) (h' : P V') (f : V ⟶ V') i v a, f.hom (θ V h (.single i v) a) = θ V' h' (.single i (f.hom v)) a := by
  choose A smA rel using r.rep
  obtain ⟨C, l, cpt, lc, mem, mul⟩ := r.trans
  have nat {V V'} (h : P V) (h' : P V') (f : V ⟶ V') (b : Hs) (w : V) : f.hom (A V h b w) = A V' h' b (f.hom w) := by
    obtain ⟨x, m⟩ := r.ex b.1 b.2
    obtain ⟨_, e⟩ := rel V h _ m
    obtain ⟨_, e'⟩ := rel V' h' _ m
    rw [← e, ← e', map_smul, Rep.hom_comm_apply]
  let L := GA K N ⧸ Tr.off S (cong p K N)
  have basis (q : L) := BorelIwasawa.tower.exists_basis (R := ℤ) (χ := 1) r.cl .one {a | a ∈ Z₀ ∧ ↑a = q} {a | a ∈ Z ∧ ↑a = q}
  choose J e ind zer uni using basis
  let θ V (h : P V) : ((Σ q, J q) →₀ V) →ₗ[R] GA K N → V :=
    Finsupp.lsum R fun i => LinearMap.pi fun a => if (a : L) = i.1 then e i.1 i.2 a • A V h (l a) else 0
  have single (V : Rep.{0} R H) (h : P V) q (k : J q) (v : V) (a) : θ V h (.single ⟨q, k⟩ v) a = if (a : L) = q then A V h (l a) (e q k a • v) else 0 := by
    simp only [θ, Finsupp.lsum_single, LinearMap.pi_apply]
    split_ifs <;> simp
  have formula (V : Rep.{0} R H) (h : P V) (w : (Σ q, J q) →₀ V) (a) :
      θ V h w a = A V h (l a) (Ind.comb (e a) (w.comapDomain (Sigma.mk (a : L)) sigma_mk_injective.injOn) a) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, Pi.add_apply, hx, hy, Finsupp.comapDomain_add_of_injective sigma_mk_injective, map_add, Pi.add_apply, map_add]
    | single i v =>
      obtain ⟨q, k⟩ := i
      rw [single]
      split_ifs with g
      · subst g
        rw [Finsupp.comapDomain_single, Ind.comb_single]
      · rw [show Finsupp.comapDomain (Sigma.mk (a : L)) (Finsupp.single ⟨q, k⟩ v) _ = 0 by ext j; simp [Ne.symm g], map_zero, Pi.zero_apply, map_zero]
  have unit (V : Rep.{0} R H) (h : P V) (b : Hs) {w : V} (z : A V h b w = 0) : w = 0 := (map_eq_zero_iff _ ((A V h).apply_bijective b).1).1 z
  choose E hE using fun V => ExactFreeChains.exists_lattices (p := p) (S := S) (𝔅 := 𝔅) V r.off
  refine ⟨Σ q, J q, θ, fun V h w => ⟨?_, ArtinAllFields.Ch.mem_vanish.2 fun a m => ?_⟩, fun V h w z => Finsupp.ext fun ⟨q, k⟩ => ?_,
    fun V h F hF F0 => ?_, fun V V' h h' f i v a => ?_⟩
  · induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single i v =>
      obtain ⟨q, k⟩ := i
      obtain ⟨u, hu⟩ : ∃ u : GA K N → V, ∀ a, u a = A V h (l a) (e q k a • v) := ⟨_, fun _ => rfl⟩
      have eqv : ∀ b ∈ 𝔅, ∀ a, b.2.2 • V.ρ b.2.1 (u (a * b.1)) = u a := fun b m a => by
        obtain ⟨m, k'⟩ := rel V h b m
        rw [k', hu, hu, (ind q k).eqv a ⟨_, m⟩, MonoidHom.one_apply, one_smul, ← mul a ⟨_, m⟩, map_mul]
        rfl
      have lcu : IsLocallyConstant u := by
        rw [funext hu]
        exact Par.lc_apply (F := fun a w => A V h (l a) w) (fun w => (smA V h w).comp_continuous lc) ((ind q k).lc.comp (· • v))
      have ev : ∀ᶠ x in 𝓝 1, ∀ a ∈ C, u (x * a) - u a = 0 := cpt.eventually_forall_of_forall_eventually fun a _ => by
        simpa using ((lcu.comp_continuous continuous_mul).sub (lcu.comp_continuous continuous_snd)).eventually_eq (1, a)
      have meets (a) : ∃ b ∈ 𝔅, a * b.1 ∈ C := let ⟨x, m⟩ := r.ex _ (l a).2; ⟨_, m, mem a⟩
      have mu : u ∈ indSub 𝔅 V := ⟨eqv, ev.mono fun x g a => by
          obtain ⟨b, m, c⟩ := meets a
          rw [← eqv b m a, ← eqv b m (x * a), mul_assoc, sub_eq_zero.1 (g _ c)],
        C, cpt, fun a n => (meets a).elim fun b m => (n b m.1 m.2).elim⟩
      convert (E V (.single q ⟨u, mu⟩)).2 using 1
      funext a
      rw [hE, single, Finsupp.single_apply]
      by_cases g : q = (a : L)
      · simp [g, hu]
      · simp [g, Ne.symm g]
  · rw [formula, Ind.comb_apply, Finset.sum_eq_zero fun k _ => by rw [zer _ k a ⟨m, rfl⟩, zero_smul], map_zero]
  · have := (uni q V).1 (w.comapDomain (Sigma.mk q) sigma_mk_injective.injOn) fun a ⟨m, g⟩ => by
      subst g
      exact unit V h (l a) ((formula V h w a).symm.trans (ArtinAllFields.Ch.mem_vanish.1 z a m))
    simpa using DFunLike.congr_fun this k
  · obtain ⟨z, hz⟩ := (E V).surjective ⟨F, hF⟩
    have Fa (a : GA K N) : F a = (z a).1 a := by rw [← hE, hz]
    have recon (q : L) (a) : (z q).1 a = A V h (l a) ((z q).1 (a * (l a).1)) := by
      obtain ⟨x, m⟩ := r.ex _ (l a).2
      obtain ⟨_, g⟩ := rel V h _ m
      exact ((z q).2.1 _ m a).symm.trans (g _)
    have key (q : L) : ∃ w, ∀ a ∈ {a : GA K N | a ∈ Z ∧ ↑a = q}, Ind.comb (e q) w a = (z q).1 (a * (l a).1) := by
      refine (uni q V).2 _ ⟨fun a b => ?_, (Ind.lc_of_smooth (z q).2.2.1).comp_continuous (continuous_id.mul (continuous_subtype_val.comp lc)),
        C, cpt, fun a _ => ⟨l a, mem a⟩⟩ fun a ⟨m, g⟩ => unit V h (l a) ?_
      · rw [MonoidHom.one_apply, one_smul, ← mul a b, Subgroup.coe_mul, mul_assoc]
      · rw [← recon, ← g, ← Fa]; exact ArtinAllFields.Ch.mem_vanish.1 F0 a m
    choose w hw using key
    let W : (Σ q, J q) →₀ V := ∑ q ∈ z.support, (w q).mapDomain (Sigma.mk q)
    refine ⟨W, ArtinAllFields.Ch.mem_vanish.2 fun a m => sub_eq_zero.2 ?_⟩
    have put (q) (x : J q →₀ V) : θ V h (x.mapDomain (Sigma.mk q)) a = if (a : L) = q then A V h (l a) (Ind.comb (e q) x a) else 0 := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [Finsupp.mapDomain_add, map_add, Pi.add_apply, hx, hy]
        split_ifs <;> simp
      | single k v => rw [Finsupp.mapDomain_single, single, Ind.comb_single]
    rw [map_sum, Finset.sum_apply]
    simp only [put, Finset.sum_ite_eq]
    split_ifs with g
    · rw [hw _ a ⟨m, rfl⟩, ← recon, Fa]
    · rw [Fa, Finsupp.notMem_support_iff.1 g]; rfl
  · obtain ⟨q, k⟩ := i
    rw [single, single]
    split_ifs
    · rw [nat h h' f, map_zsmul]
    · exact map_zero _

end ArtinAllFieldsProofs.CoefficientDirectSum
