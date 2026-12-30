import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open R
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {L L' : LimitField p} {σ : Type} {v x : Place p} {S S' W Q F : Set (Place p)} {g h : 𝔾 p}
  {a : 𝔾 p → ℤ_[p]}

theorem cc (hL : IsFld D L) : D.c * D.c ∈ L := hL.reached.N_le D.c_sq
theorem bdd_union (h : Bdd S) (h' : Bdd S') : Bdd (S ∪ S') := by unfold Bdd; rw [Set.image_union]; exact Set.Finite.union h h'
theorem bdd_subset (h : Bdd S') (k : S ⊆ S') : Bdd S := Set.Finite.subset h (Set.image_mono k)
theorem bdd_level (h : Bdd S) : ∃ T, (∀ K : Subgroup (𝔾 p), IsLevel K T) ∧ S ⊆ T :=
  ⟨_, fun _ => ((isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ h)).mono le_top, fun v hv => .inr ⟨v, hv, 1, trivial, one_smul _ _⟩⟩
theorem c_mem_iff (hL : IsFld D L) (h : IsCStablePrimeSet D L S) : D.c • v ∈ S ↔ v ∈ S :=
  ⟨fun k => (h.stable.smul_mem_iff (cc hL)).1 (by rw [mul_smul]; exact h.cStable _ k), h.cStable v⟩
theorem cSet_union (h : IsCStablePrimeSet D L S) (h' : IsCStablePrimeSet D L S') : IsCStablePrimeSet D L (S ∪ S') := ⟨h.1.union h'.1, fun v => Or.imp (h.2 v) (h'.2 v)⟩
theorem isCStablePrimeSet_pR (hL : IsFld D L) : IsCStablePrimeSet D L D.pR := ⟨D.isGoodModulus_basePlaces.toIsPrimeSet.mono hL.reached.le_K, D.conjStable_basePlaces⟩
theorem cSet_sym (hL : IsFld D L) (h : IsPrimeSet L S) : IsCStablePrimeSet D L {v | v ∈ S ∨ D.c • v ∈ S} where
  stable g hg v := Or.imp (h.stable g hg v) fun k => by simpa [mul_smul] using h.stable _ (hL.conj_mem g hg) _ k
  finite := h.finite.subset (by rintro _ ⟨v, k | k, rfl⟩ <;> exact ⟨_, k, by simp⟩)
  cStable v k := k.symm.imp id fun k => by simpa [mul_smul] using h.stable _ (cc hL) _ k

variable (L) in
structure IsAdd (S W : Set (Place p)) (a : 𝔾 p → ℤ_[p]) : Prop where
  mul : ∀ g ∈ L, ∀ h ∈ L, a (g * h) = a g + a h
  cont : Continuous fun g : L.toSubgroup => a g
  unr : ∀ v ∉ S, ∀ g ∈ v.I, g ∈ L → a g = 0
  triv : ∀ v ∈ W, ∀ g ∈ v.D, g ∈ L → a g = 0

variable (L S W) in
def add : Submodule ℤ_[p] (𝔾 p → ℤ_[p]) where
  carrier := {a | IsAdd L S W a}
  zero_mem' := ⟨by simp, continuous_const, by simp, by simp⟩
  add_mem' a b := ⟨fun g hg h hh => by simp only [Pi.add_apply, a.1 g hg h hh, b.1 g hg h hh]; ring, a.2.add b.2,
    fun v hv g hg l => by simp [a.3 v hv g hg l, b.3 v hv g hg l], fun v hv g hg l => by simp [a.4 v hv g hg l, b.4 v hv g hg l]⟩
  smul_mem' t _ a := ⟨fun g hg h hh => by simp [a.1 g hg h hh, mul_add], continuous_const.mul a.2,
    fun v hv g hg l => by simp [a.3 v hv g hg l], fun v hv g hg l => by simp [a.4 v hv g hg l]⟩

namespace IsAdd
variable (k : IsAdd L S W a)
include k
def hom : L.toSubgroup →ₜ* Multiplicative ℤ_[p] := ⟨MonoidHom.mk' (fun g => .ofAdd (a g)) fun g h => k.mul g g.2 h h.2, k.cont⟩
theorem one : a 1 = 0 := map_one k.hom
theorem inv (hg : g ∈ L) : a g⁻¹ = -a g := map_inv k.hom ⟨g, hg⟩
theorem pow (hg : g ∈ L) (n : ℕ) : a (g ^ n) = n • a g := map_pow k.hom ⟨g, hg⟩ n
theorem conj (hg : g ∈ L) (hh : h ∈ L) : a (g * h * g⁻¹) = a h := by
  rw [k.mul _ (mul_mem hg hh) _ (inv_mem hg), k.mul g hg h hh, k.inv hg]; ring
theorem mono {W'} (s : S ⊆ S') (w : W' ⊆ W) : IsAdd L S' W' a := ⟨k.1, k.2, fun v hv => k.3 v fun e => hv (s e), fun v hv => k.4 v (w hv)⟩
theorem cconj (hL : IsFld D L) (s : IsCStablePrimeSet D L S) (w : D.CStable W) : IsAdd L S W fun g => a (D.c * g * D.c⁻¹) where
  mul g hg h hh := by rw [← k.mul _ (hL.conj_mem g hg) _ (hL.conj_mem h hh), conj_mul]
  cont := (k.cont.comp (f := fun g : L.toSubgroup => ⟨D.c * g * D.c⁻¹, hL.conj_mem g g.2⟩) (by fun_prop) :)
  unr v hv g hg l := k.unr _ (mt (c_mem_iff hL s).1 hv) _ (Place.conj_mem_I_smul.2 hg) (hL.conj_mem g l)
  triv v hv g hg l := k.triv _ (w v hv) _ (Place.conj_mem_D_smul.2 hg) (hL.conj_mem g l)
end IsAdd

variable (D L) in
structure Kind (anti : Prop) (S W : Set (Place p)) (a : 𝔾 p → ℤ_[p]) : Prop extends IsAdd L S W a where
  anti : anti → ∀ g ∈ L, a (D.c * g * D.c⁻¹) = -a g

theorem IsAdd.minus (k : IsAdd L S W a) (hL : IsFld D L) (s : IsCStablePrimeSet D L S) (w : D.CStable W) (anti) :
    Kind D L anti S W fun g => a g - a (D.c * g * D.c⁻¹) :=
  ⟨(add L S W).sub_mem k (k.cconj hL s w), fun _ g hg => by rw [neg_sub, ← k.conj (cc hL) hg]; simp [mul_assoc]⟩

theorem extend (o : Aux.Onto L ℤ_[p] F Q) (hv : v ∈ F) (f : ↥(v.D ⊓ L) →ₜ* Multiplicative ℤ_[p]) :
    ∃ a, IsAdd L (v.prime L ∪ Q) (F \ v.prime L) a ∧ ∀ g (hg : g ∈ v.D ⊓ L), a g = (f ⟨g, hg⟩).toAdd := by
  classical
  obtain ⟨b, h1, h2, h3⟩ := o (fun _ : Unit => v) (fun _ => hv) (fun _ _ _ _ _ => rfl) fun _ => f
  obtain ⟨a, e⟩ : ∃ a : 𝔾 p → ℤ_[p], ∀ g (hg : g ∈ L), a g = (b ⟨g, hg⟩).toAdd :=
    ⟨fun g => if hg : g ∈ L then (b ⟨g, hg⟩).toAdd else 0, fun _ hg => dif_pos hg⟩
  have t : ∀ x ∈ F \ v.prime L, ∀ g ∈ x.D, g ∈ L → a g = 0 := fun x hx g hg l => (e g l).trans (h2 x hx.1 (fun _ => hx.2) _ hg)
  refine ⟨a, ⟨fun g hg h hh => ?_, Continuous.congr b.continuous fun g => (e g g.2).symm, fun x hx g hg l => ?_, t⟩, fun g hg => (e g hg.2).trans (h1 () _ hg.1)⟩
  · rw [e g hg, e h hh, e _ (mul_mem hg hh)]; exact map_mul b ⟨g, hg⟩ ⟨h, hh⟩
  · by_cases m : x ∈ F
    · exact t x ⟨m, fun k => hx (.inl k)⟩ g (x.I_le_D hg) l
    · exact (e g l).trans (h3 x (fun k => k.elim m fun k => hx (.inr k)) _ hg)

theorem extend_kind (anti : Prop) (hL : IsFld D L) (o : Aux.Onto L ℤ_[p] F Q) (hF : D.CStable F) (s : IsCStablePrimeSet D L S) (q : Q ⊆ S) (w : IsCStablePrimeSet D L W) (wF : W ⊆ F)
    (hv : v ∈ F) (nw : v ∉ W) (ni : ¬ Inert D L v) (f : ↥(v.D ⊓ L) →ₜ* Multiplicative ℤ_[p]) (u : v ∈ S ∨ ∀ g : ↥(v.D ⊓ L), ↑g ∈ v.I → f g = 1) :
    ∃ a, Kind D L anti S W a ∧ (∀ g (hg : g ∈ v.D ⊓ L), a g = (f ⟨g, hg⟩).toAdd) ∧
      ∀ x ∈ F, x ∉ v.prime L → (anti → D.c • x ∉ v.prime L) → ∀ g ∈ x.D ⊓ L, a g = 0 := by
  obtain ⟨a, k, e⟩ := extend o hv f
  have k' : IsAdd L S W a := by
    refine ⟨k.1, k.2, fun x hx g hg l => ?_, fun x hx => k.triv x ⟨wF hx, (System.disjoint_prime w.stable nw).notMem_of_mem_left hx⟩⟩
    by_cases m : x ∈ v.prime L
    · obtain ⟨y, hy, rfl⟩ := m
      have i := Place.mem_I_smul.1 hg
      rw [← k.conj (inv_mem hy :) l, inv_inv, e _ ⟨v.I_le_D i, mul_mem (mul_mem (L.toSubgroup.inv_mem hy) l) hy⟩, u.resolve_left (mt (s.stable y hy v) hx) _ i]; rfl
    · exact k.unr x (fun k => k.elim m fun k => hx (q k)) g hg l
  have z : ∀ x ∈ F, D.c • x ∉ v.prime L → ∀ g ∈ x.D ⊓ L, a (D.c * g * D.c⁻¹) = 0 := fun x hx n g hg =>
    k.triv _ ⟨hF x hx, n⟩ _ (Place.conj_mem_D_smul.2 hg.1) (hL.conj_mem g hg.2)
  by_cases an : anti
  · exact ⟨_, k'.minus hL s w.cStable _, fun g hg => by rw [z v hv ni g hg, sub_zero, e],
      fun x hx n n' g hg => by rw [z x hx (n' an) g hg, k.triv x ⟨hx, n⟩ g hg.1 hg.2, sub_zero]⟩
  · exact ⟨a, ⟨k', fun h => (an h).elim⟩, e, fun x hx n _ g hg => k.triv x ⟨hx, n⟩ g hg.1 hg.2⟩

theorem exists_aux [Finite σ] {C : Ctx D} (hL : IsFld D L) {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.IsChar L (χ s) ∧ C.Nondeg L (χ s)) (hF : IsLevel ⊤ F) :
    ∃ Q, IsCStablePrimeSet D L Q ∧ Aux.Onto L ℤ_[p] F Q ∧ ∀ v ∈ Q, v ∉ F ∧ v.IsDeep L ∧ D.Good v ∧ ∀ s, C.Moves L (χ s) v := by
  obtain ⟨𝒜, op, de, mv⟩ := Ctx.exists_dense hL.reached fun s => ⟨.inl (h s).1, (h s).2⟩
  have op' : IsOpen (𝒜 ∩ {g | D.c⁻¹ * g * D.c ∈ 𝒜}) := op.inter (op.preimage (by fun_prop))
  have back : ∀ g ∈ L, D.c⁻¹ * g * D.c ∈ L := fun g hg => by
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (cc hL)) (hL.conj_mem g hg)) (cc hL)
  obtain ⟨Q, ax, dp, o⟩ := Aux.exists_onto (K := L) (𝒜 := 𝒜 ∩ {g | D.c⁻¹ * g * D.c ∈ 𝒜}) D.p_ne_two (D.K_complex.mono hL.reached.le_K) (hF.mono le_top)
    (.of_dense fun g hg => mem_closure_iff.2 fun U oU gU => by
      obtain ⟨x, xU, xA, xL⟩ := mem_closure_iff.1 (de hg) U oU gU
      obtain ⟨y, yU, yA, yL⟩ := mem_closure_iff.1 (de (a := D.c⁻¹ * x * D.c) ⟨back x xL.1, Subgroup.Normal.conj_mem' (H := epsKer p) inferInstance x xL.2 _⟩)
        {y | D.c * y * D.c⁻¹ ∈ U ∩ 𝒜} ((oU.inter op).preimage (by fun_prop)) (by simp [mul_assoc, xU, xA])
      exact ⟨_, yU.1, ⟨yU.2, by simpa [mul_assoc] using yA⟩, hL.conj_mem y yL.1, Subgroup.Normal.conj_mem (H := epsKer p) inferInstance y yL.2 _⟩)
  refine ⟨_, cSet_sym hL ax.primeSet, o.mono fun _ => .inl, fun v hv => ?_⟩
  have key : ∀ x : Place p, x.IsMoving → ∀ g ∈ 𝒜, g ∈ x.D → ∀ y ∈ L, D.Good (y • x) ∧ ∀ s, C.Moves L (χ s) (y • x) := fun x m g hg d y hy =>
    ⟨(D.good_smul (D.K_le_F (hL.reached.le_K hy))).2 ⟨m.not_mem_pPlaces, g, d, (mv g hg).2.1⟩,
      fun s => ((mv g hg).2.2 x d s).smul hL.reached.le_K (.inl (h s).1) hy⟩
  rcases hv with hv | hv <;> obtain ⟨q, qQ, ⟨y, hy, e⟩, ov, -, -, m⟩ := ax.frob _ hv
  · exact ⟨by simpa using ax.avoid v hv 1, dp v hv, e ▸ key q.w (ax.isMoving qQ) _ (m op').1 ov.isFrob.mem_D y hy⟩
  · refine ⟨by simpa using ax.avoid _ hv D.c⁻¹, ⟨Place.isMoving_smul.1 (dp _ hv).1, fun g hg => ?_⟩, ?_⟩
    · simpa using (dp _ hv).2 (x := D.c * g * D.c⁻¹) ⟨Place.conj_mem_D_smul.2 hg.1, hL.conj_mem g hg.2⟩
    · simpa [mul_smul, e] using key (D.c⁻¹ • q.w) (Place.isMoving_smul.2 (ax.isMoving qQ)) _ (m op').2
        (by simpa [Place.mem_D_smul, mul_assoc] using ov.isFrob.mem_D) _ (back y hy)

section vector
variable [Fintype σ] (N : Submodule ℤ_[p] (σ → ℤ_[p]))

theorem exists_param : ∃ (n : ℕ) (e : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] σ → ℤ_[p]), Topology.IsClosedEmbedding e ∧ Set.range e = N := by
  obtain ⟨n, b⟩ := N.basisOfPid (Pi.basisFun _ σ)
  exact ⟨n, N.subtype ∘ₗ b.equivFun.symm.toLinearMap, (LinearMap.continuous_on_pi _).isClosedEmbedding (Subtype.val_injective.comp b.equivFun.symm.injective),
    (b.equivFun.symm.surjective.range_comp Subtype.val).trans Subtype.range_val⟩

theorem extend_mem (o : Aux.Onto L ℤ_[p] F Q) (hv : v ∈ F) {q : σ → 𝔾 p → ℤ_[p]} (hq : ∀ s, IsAdd L S W (q s)) (m : ∀ g ∈ v.D ⊓ L, (q · g) ∈ N) :
    ∃ b : σ → 𝔾 p → ℤ_[p], (∀ s, IsAdd L (v.prime L ∪ Q) (F \ v.prime L) (b s)) ∧ (∀ g, (b · g) ∈ N) ∧ ∀ s, ∀ g ∈ v.D ⊓ L, b s g = q s g := by
  obtain ⟨n, e, em, r⟩ := exists_param N
  choose f hf using fun g : ↥(v.D ⊓ L) => (r.symm.subset (m g g.2) : ∃ y, e y = _)
  have fm : ∀ g h, f (g * h) = f g + f h := fun g h => em.injective (by rw [map_add, hf, hf, hf]; exact funext fun s => (hq s).mul g g.2.2 h h.2.2)
  have fc : Continuous f := em.continuous_iff.2 (Continuous.congr (continuous_pi fun s =>
    (hq s).cont.comp (f := fun g : ↥(v.D ⊓ L) => (⟨g, g.2.2⟩ : L.toSubgroup)) (by fun_prop)) fun g => (hf g).symm)
  choose a k ha using fun i => extend o hv ⟨MonoidHom.mk' (fun g => .ofAdd (f g i)) fun g h => congrFun (fm g h) i, continuous_ofAdd.comp ((continuous_apply i).comp fc)⟩
  refine ⟨fun s g => e (a · g) s, fun s => ?_, fun g => r.subset ⟨_, rfl⟩, fun s g hg => congrFun ((congrArg e (funext fun i => ha i g hg)).trans (hf ⟨g, hg⟩)) s⟩
  have : (fun g => e (a · g) s) = ∑ i, e (fun j => if i = j then 1 else 0) s • a i := by
    funext g; rw [e.pi_apply_eq_sum_univ]; simp [mul_comm]
  beta_reduce; rw [this]
  exact (add L _ _).sum_mem fun i _ => (add L _ _).smul_mem _ (k i)

theorem correct (o : Aux.Onto L ℤ_[p] F Q) (hF : IsPrimeSet L F) (hS : IsStable L S) (hW : IsStable L W) (wF : W ⊆ F) {q : σ → 𝔾 p → ℤ_[p]}
    (hq : ∀ s, IsAdd L F ∅ (q s)) (u : ∀ v ∉ S, ∀ g ∈ v.I ⊓ L, (q · g) ∈ N) (t : ∀ v ∈ W, ∀ g ∈ v.D ⊓ L, (q · g) ∈ N) :
    ∃ a : σ → 𝔾 p → ℤ_[p], (∀ s, IsAdd L (S ∪ Q) W (a s)) ∧ ∀ g, (q · g) - (a · g) ∈ N := by
  have loc : ∀ v ∈ F, ∃ b : σ → 𝔾 p → ℤ_[p], (∀ s, IsAdd L (v.prime L ∪ Q) (F \ v.prime L) (b s)) ∧ (∀ g, (b · g) ∈ N) ∧
      ∀ s, ∀ g ∈ v.D ⊓ L, v ∈ W ∨ v ∉ S ∧ g ∈ v.I → b s g = q s g := by
    intro v hv
    by_cases w : v ∈ W
    · obtain ⟨b, h1, h2, h3⟩ := extend_mem N o hv hq (t v w)
      exact ⟨b, h1, h2, fun s g hg _ => h3 s g hg⟩
    by_cases s : v ∈ S
    · exact ⟨0, fun _ => (add L _ _).zero_mem, fun _ => N.zero_mem, by simp [w, s]⟩
    obtain ⟨f, f0, f1⟩ := v.exists_unramChar L
    obtain ⟨φ, hφ⟩ := v.exists_isFrob L
    obtain ⟨a, k, e⟩ := extend o hv f
    have a0 : ∀ g ∈ v.I ⊓ L, a g = 0 := fun g hg => (e g ⟨v.I_le_D hg.1, hg.2⟩).trans (f0 _ hg.1)
    have a1 : a φ = 1 := (e φ ⟨hφ.mem_D, hφ.mem⟩).trans (f1 _ hφ)
    let r := fun s => q s - q s φ • a
    have hr : ∀ s, IsAdd L .univ ∅ (r s) := fun s => (add L _ _).sub_mem ((hq s).mono (by simp) le_rfl) ((add L _ _).smul_mem _ (k.mono (by simp) (by simp)))
    let H : Subgroup (𝔾 p) := {
      carrier := L ∩ (fun g s => r s g) ⁻¹' N
      one_mem' := ⟨one_mem L, by simp only [Set.mem_preimage, (hr _).one]; exact N.zero_mem⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, by simp only [Set.mem_preimage, (hr _).mul _ x.1 _ y.1]; exact N.add_mem x.2 y.2⟩
      inv_mem' := fun x => ⟨inv_mem x.1, by simp only [Set.mem_preimage, (hr _).inv x.1]; exact N.neg_mem x.2⟩ }
    obtain ⟨_, _, em, rg⟩ := exists_param N
    obtain ⟨b, h1, h2, h3⟩ := extend_mem N o hv hr fun g hg => (hφ.D_le (H := H)
      (ContinuousOn.preimage_isClosed_of_isClosed (continuousOn_iff_continuous_restrict.2 (continuous_pi fun s => (hr s).cont)) L.isClosed (rg ▸ em.isClosed_range))
      (fun g hg => ⟨hg.2, by simpa [r, a0 g hg] using u v s g hg⟩) ⟨hφ.mem, by simpa [r, a1, Pi.zero_def] using N.zero_mem⟩ hg).2
    exact ⟨b, h1, h2, fun s g hg c => by simp [h3 s g hg, r, a0 g ⟨(c.resolve_left w).2, hg.2⟩]⟩
  obtain ⟨n, v, hv⟩ := hF.exists_reps
  choose b h1 h2 h3 using fun i => loc _ (hv.mem i)
  have k : ∀ s, IsAdd L (F ∪ Q) ∅ (q s - ∑ i, b i s) := fun s => (add L _ _).sub_mem ((hq s).mono Set.subset_union_left le_rfl)
    ((add L _ _).sum_mem fun i _ => (h1 i s).mono (Set.union_subset_union_left _ (System.prime_subset hF.stable (hv.mem i))) (by simp))
  have z : ∀ s, ∀ x ∈ F, ∀ g ∈ x.D, g ∈ L → x ∈ W ∨ x ∉ S ∧ g ∈ x.I → (q s - ∑ i, b i s) g = 0 := by
    intro s x hx g hg l c
    obtain ⟨i, y, hy, rfl⟩ := hv.surj x hx
    rw [hW.smul_mem_iff hy, hS.smul_mem_iff hy, Place.mem_I_smul] at c
    have m : y⁻¹ * g * y ∈ (v i).D ⊓ L := ⟨Place.mem_D_smul.1 hg, mul_mem (mul_mem (L.toSubgroup.inv_mem hy) l) hy⟩
    rw [← (k s).conj (inv_mem hy :) l, inv_inv, Pi.sub_apply, Finset.sum_apply, Fintype.sum_eq_single i, h3 i s _ m c, sub_self]
    exact fun j ne => (h1 j s).triv _ ⟨hv.mem i, fun ⟨g, hg, e⟩ => ne (hv.inj _ _ g hg e)⟩ _ m.1 m.2
  refine ⟨_, fun s => ⟨(k s).1, (k s).2, fun x hx g hg l => ?_, fun x hx g hg l => z s x (wF hx) g hg l (.inl hx)⟩, fun g => ?_⟩
  · by_cases m : x ∈ F
    · exact z s x m g (x.I_le_D hg) l (.inr ⟨fun e => hx (.inl e), hg⟩)
    · exact (k s).unr x (fun e => e.elim m fun e => hx (.inr e)) g hg l
  · convert N.sum_mem (t := .univ) fun i _ => h2 i g using 1; funext s; simp

theorem correct_anti (anti : Prop) (hL : IsFld D L) (hS : IsCStablePrimeSet D L S) (hW : D.CStable W) {q : σ → 𝔾 p → ℤ_[p]}
    (hq : ∀ s, IsAdd L S W (q s)) (t : anti → ∀ g ∈ L, (q · (g * (D.c * g * D.c⁻¹))) ∈ N) :
    ∃ a : σ → 𝔾 p → ℤ_[p], (∀ s, Kind D L anti S W (a s)) ∧ ∀ g ∈ L, (q · g) - (a · g) ∈ N := by
  by_cases an : anti
  swap
  · exact ⟨q, fun s => ⟨hq s, fun h => (an h).elim⟩, by simp⟩
  obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (Nat.coprime_two_right.2 D.p_odd))).exists_right_inv
  refine ⟨_, fun s => IsAdd.minus ((add L S W).smul_mem u (hq s)) hL hS hW _, fun g hg => ?_⟩
  convert N.smul_mem u (t an g hg) using 1; funext s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (hq s).mul g hg _ (hL.conj_mem g hg)]
  push_cast at hu; linear_combination -q s g * hu

end vector
end ArtinSoluble.G.CharacterDominance
