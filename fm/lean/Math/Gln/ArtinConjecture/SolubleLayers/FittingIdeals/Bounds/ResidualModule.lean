import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bounds.LocalTriviality
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.BoundsAlgebra
namespace ArtinSoluble.R.Iota
open Bounds
open DiscreteCohomology Setting
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
  {T : D.Tower} {ρ : Representation A D.GK V} {B B' L : D.Layer} {h h' : D.GK → V}
  {lam : ℤ_[p]ˣ} {𝔫 : Ideal A} {I : Iota T lam 𝔫 ρ} {W : Submodule A V}

theorem Large.exists_transvection (hW : I.Large W B L) (hn : ¬ W ≤ Z0 ρ T.H1) :
    ∃ (x : D.GK) (a : V), (x : 𝔾 p) ∈ T.H1 ∧ a ∈ W ∧ a ≠ 0 ∧ a ∈ Z0 ρ B.U ∧
      ∀ d (hd : d ∈ D.Kc), ∃ m ∈ W, a = ρ (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) x) m - m := by
  obtain ⟨Z, -, hZ⟩ := exists_fixer hW.fixed
  let G := D.Kc.toSubgroup
  let Z' := (Z.toSubgroup.subgroupOf G).normalCore
  have : (D.Kω.toSubgroup.subgroupOf G).Normal := ⟨fun x hx g => D.conj_mem_Kω (D.basicData_Kc_le_F g.2) hx⟩
  have : (T.H1.subgroupOf G).Normal := ⟨fun x hx g =>
    ⟨Tower.mem_H.2 fun B hB => B.conj_mem _ g.2 _ (Tower.mem_H.1 hx.1 B hB), D.conj_mem_K1 (D.basicData_Kc_le_F g.2) hx.2⟩⟩
  obtain ⟨n, hLn⟩ := Bounds.pow_mem L
  have hLZ : L.U ≤ Z := fun g hg => (hZ ⟨g, L.le_K hg⟩).2 fun v hv => hW.fixed hv _ hg
  obtain ⟨x, hx, hxZ, hc, he⟩ := exists_central_eigen_mod (p := p) Z' (D.Kω.toSubgroup.subgroupOf G) (T.H1.subgroupOf G)
    (fun g hg => ⟨n, fun d => hLZ (L.conj_mem _ d.2 _ (hLn _ hg))⟩) (fun g hg => D.K1_le_Kω hg.2)
    (fun h => hn fun v hv g hg => (hZ g).1 (Subgroup.normalCore_le (Z.toSubgroup.subgroupOf G) (@h ⟨g, D.setting_le_conjugationFixedField g.2⟩ hg)) v hv)
    (fun g => D.mem_Kω.2 ⟨by
      rcases D.mem_Kc.1 g.2 with h | h
      · exact D.K.mul_mem h h
      · simpa [mul_assoc] using D.K.mul_mem (D.K.mul_mem (D.conj_mem_K D.c_mem_F h) (D.N_le_K D.c_sq)) h, by simp⟩)
  have act (a b : G) (ha : (a : 𝔾 p) ∈ D.K) (hb : (b : 𝔾 p) ∈ D.K) (e : (a : G ⧸ Z') = b) (v : V) (hv : v ∈ W) :
      ρ ⟨a, ha⟩ v = ρ ⟨b, hb⟩ v := by
    have := (hZ ((⟨a.1, ha⟩ : D.GK)⁻¹ * (⟨b.1, hb⟩ : D.GK))).1 (Subgroup.normalCore_le (Z.toSubgroup.subgroupOf G) (QuotientGroup.eq.1 e)) v hv
    simpa only [map_mul, Module.End.mul_apply, Representation.self_inv_apply] using (congrArg (ρ ⟨a, ha⟩) this).symm
  let y : D.GK := ⟨x, D.K1_le_K hx.2⟩
  have he' (d : 𝔾 p) (hd : d ∈ D.Kc) : (∀ v ∈ W, ρ (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) y) v = ρ y v) ∨
      ∀ v ∈ W, ρ (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) y) v = ρ y⁻¹ v :=
    (he ⟨d, hd⟩).imp (act _ _ (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) y).2 y.2) (act _ _ (D.conjGaloisGroupK d (D.basicData_Kc_le_F hd) y).2 y⁻¹.2)
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W, ρ y w ≠ w := by
    by_contra! h
    refine hxZ fun d => (hZ (D.conjGaloisGroupK d (D.basicData_Kc_le_F d.2) y)).2 fun v hv => ?_
    rcases he' d d.2 with e | e <;> rw [e v hv]
    exacts [h v hv, (hZ y⁻¹).1 (Z.inv_mem ((hZ y).2 h)) v hv]
  obtain ⟨_, ⟨m, hm, rfl⟩, ha0, ha⟩ := exists_fixed (ρ := ρ) (L := L) I.torsion B (W.map (ρ y - 1)) (by
      rintro g hg _ ⟨v, hv, rfl⟩
      have : ρ (g * y * g⁻¹) (ρ g v) = ρ y (ρ g v) :=
        act _ _ (g * y * g⁻¹).2 y.2 (hc ⟨g, D.setting_le_conjugationFixedField g.2⟩ (B.le_Kω hg)) _ (hW.stable g v hv)
      exact ⟨ρ g v, hW.stable g v hv, by simp [← this]⟩)
    (w := ρ y w - w) ⟨w, hw, rfl⟩ (sub_ne_zero.2 hw0) (hW.fixed (W.sub_mem (hW.stable y w hw) hw))
  refine ⟨y, ρ y m - m, hx, W.sub_mem (hW.stable y m hm) hm, ha0, ha, fun d hd => ?_⟩
  rcases he' d hd with e | e
  · exact ⟨m, hm, by rw [e m hm]⟩
  · have := W.neg_mem (hW.stable y m hm)
    exact ⟨_, this, by rw [e _ this, map_neg, Representation.inv_self_apply]; abel⟩

variable (I)
include I

theorem trivial_H1 : TrivialOn ρ T.H1 := by
  intro g hg v
  obtain ⟨W, B₀, L, hW, hv⟩ := I.exists_large (Set.finite_singleton v)
  suffices W ≤ Z0 ρ T.H1 from this (hv rfl) g hg
  by_contra hn
  obtain ⟨x, a, hx, haW, ha0, ha, hd⟩ := hW.exists_transvection hn
  obtain ⟨B, B', ν, y, l, o, hB', hy, hyB, ν1, νm, ν0⟩ := exists_nu hW.isOver.bot (L.U ⊓ D.K1)
  have := AddCommGroup.zmodModule I.torsion
  have hv (g : D.GK) : ν g • a ∈ W := ZMod.smul_mem haW _
  have h0 (g : D.GK) (hg : (g : 𝔾 p) ∈ B'.U) : ν g • a = 0 := by rw [(ν0 g (o.le hg)).2 hg, zero_smul]
  obtain ⟨ψ, r⟩ := hW.total B l o.bot (fun g => ν g • a)
    (o.mem_Z1p_of_cocycle h0 fun g g' hg hg' => by rw [νm g g' hg hg', add_smul, ZMod.map_smul, ha g (l hg)]) hv
  have ψ0 (g : D.GK) (hg : (g : 𝔾 p) ∈ B'.U) (h1 : (g : 𝔾 p) ∈ D.K1) : ψ g = 0 :=
    I.eq_zero (I.congr (I.anti r hB' o.le) h0 fun _ _ _ => rfl) g hg h1
  have hxB' := Tower.mem_H.1 hx.1 B' hB'
  have ψy : ψ y = 0 := by
    have := (hW.anti o.bot l).loc r hv (x * y) (B.U.mul_mem (o.le hxB') hyB) (D.K1.mul_mem hx.2 hy.2) fun d hdK => by
      obtain ⟨m, hm, e⟩ := hd d hdK
      generalize ν _ = t
      refine ⟨t • m, ZMod.smul_mem hm t, ?_⟩
      rw [ZMod.map_smul, ← smul_sub, map_mul, map_mul, Module.End.mul_apply, hW.fixed hm (D.conjGaloisGroupK d _ y) (L.conj_mem d hdK y hy.1), e]
    simpa [(I.char r).1.2 x y ⟨o.le hxB', hx.2⟩ ⟨hyB, hy.2⟩, ψ0 x hxB' hx.2] using this
  have all (n : ℕ) (g : D.GK) (hg : (g : 𝔾 p) ∈ B.U) (h1 : (g : 𝔾 p) ∈ D.K1) (e : ν g + n = 0) : ψ g = 0 := by
    induction n generalizing g with
    | zero => exact ψ0 g ((ν0 g hg).1 (by simpa using e)) h1
    | succ n ih =>
      simpa [(I.char r).1.2 g y ⟨hg, h1⟩ ⟨hyB, hy.2⟩, ψy] using ih (g * y) (B.U.mul_mem hg hyB) (D.K1.mul_mem h1 hy.2)
        (by rw [νm g y hg hyB, ν1, ← e]; push_cast; ring)
  obtain ⟨m, hm⟩ := I.inj (I.congr r (fun _ _ => rfl) fun g hg h1 => all (-ν g).val g hg h1 (by simp))
  obtain ⟨v₀, h1, -, h3⟩ := I.invariants
  obtain ⟨c, rfl⟩ := h3 B' hB' m fun g hg => sub_eq_zero.1 ((hm g (o.le hg)).symm.trans (h0 g hg))
  exact ha0 (by simpa [ν1, h1] using hm y hyB)

theorem exists_large_rot {r : D.GK} (hr : (r : 𝔾 p) ∈ T.H) (hr1 : D.rot r = 1) {s : Set V} (hs : s.Finite) :
    ∃ W B L, I.Large W B L ∧ s ⊆ W ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∀ v ∈ W, ρ g v = (ρ r ^ (D.rot g).val) v := by
  obtain ⟨W, B₀, L, hW, hv⟩ := I.exists_large hs
  obtain ⟨Z, -, hZ⟩ := exists_fixer hW.fixed
  obtain ⟨B, hB, h⟩ := T.exists_bot_subset D.K1.isClosed Z.isOpen fun g hg h1 =>
    (hZ ⟨g, D.K1_le_K h1⟩).2 fun v _ => I.trivial_H1 _ ⟨hg, h1⟩ v
  refine ⟨W, _, _, hW.anti (hW.isOver.bot.inf hB) inf_le_left, hv, fun g hg v hv => ?_⟩
  have hrB := Tower.mem_H.1 hr B hB
  have ht := B.U.pow_mem hrB (D.rot g).val
  have hu := B.U.mul_mem (B.U.inv_mem ht) hg.2
  have := (hZ ((r ^ (D.rot g).val)⁻¹ * g)).1 (h _ hu (D.mem_K1.2 ⟨B.le_Kω hu, by
    simpa [D.rot_pow (B.le_Kω hrB), hr1] using D.rot_mul_Kω (B.le_Kω ht) (D.K_le_F (B.le_K hu))⟩)) v hv
  rw [← map_pow]
  simpa only [map_mul, Module.End.mul_apply, Representation.self_inv_apply] using congrArg (ρ (r ^ (D.rot g).val)) this

theorem h1_rot {r : D.GK} (hr : (r : 𝔾 p) ∈ T.H) (hr1 : D.rot r = 1) (f : ZMod p → V)
    (hf : ∀ i j, f (i + j) = f i + (ρ r ^ i.val) (f j)) : ∃ y, ρ r y - y = f 1 := by
  obtain ⟨W, B, L, hW, hv, hg⟩ := I.exists_large_rot hr hr1 (Set.finite_range f)
  have f0 (g : 𝔾 p) (hg : g ∈ D.K1) : f (D.rot g) = 0 := by simpa [(D.mem_K1.1 hg).2] using hf 0 0
  obtain ⟨ψ, rel⟩ := hW.total B le_rfl hW.isOver.bot (fun g => f (D.rot g))
    (hW.isOver.bot.over_K1.mem_Z1p_of_cocycle (fun g hg => f0 g hg.2) fun a b ha _ => by
      rw [hg a ha _ (hv ⟨_, rfl⟩), ← hf, ← D.rot_mul_Kω (B.le_Kω ha) (D.K_le_F b.2)]; rfl) fun g => hv ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := I.inj (I.congr rel (fun _ _ => rfl) fun x hx h1 => hW.loc rel (fun g => hv ⟨_, rfl⟩) x hx h1 fun d hd =>
    ⟨0, W.zero_mem, by simpa using f0 _ (D.conj_mem_K1 (D.basicData_Kc_le_F hd) h1)⟩)
  exact ⟨m, by rw [← hm r (Tower.mem_H.1 hr B hW.isOver.bot), ← hr1]⟩

theorem exists_equiv : ∃ (e : V ≃ₗ[A] (ZMod p → A ⧸ 𝔫)) (B L : D.Layer), I.Large ⊤ B L ∧
    (∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∀ v j, e (ρ g v) (D.rot g + j) = e v j) ∧ ∀ v j, e (ρ D.σK v) (-j) = e v j := by
  obtain ⟨r, hr, hr1⟩ := T.exists_mem_H_rot 1
  have hrω : r ∈ D.Kω := let ⟨B, hB, _⟩ := T.exists_bot; B.le_Kω (Tower.mem_H.1 hr B hB)
  lift r to D.GK using D.Kω_le_K hrω
  suffices ∃ e : V ≃ₗ[A] (ZMod p → A ⧸ 𝔫), (∀ v j, e (ρ r v) (1 + j) = e v j) ∧ ∀ v j, e (ρ D.σK v) (-j) = e v j by
    obtain ⟨e, h1, h2⟩ := this
    obtain ⟨s, hs⟩ := (Module.Finite.equiv e.symm).fg_top
    obtain ⟨W, B, L, hW, hv, hg⟩ := I.exists_large_rot hr hr1 s.finite_toSet
    obtain rfl : W = ⊤ := top_unique (hs ▸ Submodule.span_le.2 hv)
    have (n : ℕ) (v : V) (j : ZMod p) : e ((ρ r ^ n) v) (n + j) = e v j := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, add_comm n, Nat.cast_add, Nat.cast_one, add_assoc, h1, ih]
    exact ⟨e, B, L, hW, fun g h v j => by simpa [hg g h v trivial] using this (D.rot g).val v j, h2⟩
  have hV : Module.IsTorsionBySet A V 𝔫 := fun v a => I.kills a a.2 v
  let _ := hV.module
  have : IsScalarTower A (A ⧸ 𝔫) V := hV.isScalarTower
  rcases subsingleton_or_nontrivial (A ⧸ 𝔫) with _ | _
  · have := Module.subsingleton (A ⧸ 𝔫) V
    exact ⟨.ofSubsingleton _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP (A ⧸ 𝔫) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 I.p_mem)
  obtain ⟨π, hπ⟩ : ∃ π : Representation (A ⧸ 𝔫) D.GK V, ∀ g v, π g v = ρ g v :=
    ⟨⟨⟨fun g => (ρ g).extendScalarsOfSurjective Ideal.Quotient.mk_surjective, by ext; simp⟩, fun a b => by ext; simp⟩, fun _ _ => rfl⟩
  have one (g : D.GK) (hg : (g : 𝔾 p) ∈ T.H1) : π g = 1 := LinearMap.ext fun v => (hπ g v).trans (I.trivial_H1 g hg v)
  have e1 : π r ^ p = 1 := by rw [← map_pow]; exact one _ ⟨T.H.pow_mem hr p, D.pow_p_mem_K1 hrω⟩
  have e2 : π D.σK * π D.σK = 1 := by rw [← map_mul]; exact one _ ⟨Tower.mem_H.2 fun B _ => B.N_le D.σ_sq, D.N_le_K1 D.σ_sq⟩
  have e3 : π r * π D.σK * π r = π D.σK := by
    have hσ := D.K_le_F D.σ_mem_K
    have hc := D.conj_mem_Kω hσ hrω
    have := one (r * (D.σK * r * D.σK⁻¹)) ⟨T.H.mul_mem hr (Tower.mem_H.2 fun B hB =>
      B.conj_mem _ (D.setting_le_conjugationFixedField D.σ_mem_K) _ (Tower.mem_H.1 hr B hB)), D.mem_K1.2 ⟨D.Kω.mul_mem hrω hc, by
        simp [D.rot_mul_Kω hrω (D.K_le_F (D.Kω_le_K hc)), D.rot_conj hσ hrω]⟩⟩
    simpa only [← map_mul, one_mul, mul_assoc, inv_mul_cancel, mul_one] using congrArg (· * π D.σK) this
  obtain ⟨v₀, h1, h2, h3⟩ := I.invariants
  obtain ⟨b, hb, hb0⟩ := exists_perm_basis D.p_ne_two (π r) (π D.σK) e1 e2 e3 v₀ (by rw [hπ, h1]) (by rw [hπ, h1])
    (fun x hx => by
      obtain ⟨W, B, L, hW, hv, hg⟩ := I.exists_large_rot hr hr1 (Set.finite_singleton x)
      obtain ⟨a, ha⟩ := h3 B hW.isOver.bot x fun g h => by
        rw [hg g h x (hv rfl), Module.End.pow_apply, Function.iterate_fixed ((hπ r x).symm.trans hx)]
      exact ⟨a, ha⟩)
    (Ideal.Quotient.mk_surjective.forall.2 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (h2 a ha))
    (by simpa only [← map_pow, hπ] using I.h1_rot hr hr1)
  have hn (n : ℕ) : b n = (π r ^ n) (b 0) := by rw [hb, ZMod.val_natCast, ← pow_eq_pow_mod n e1]
  have br (j : ZMod p) : π r (b j) = b (1 + j) := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective j
    rw [add_comm, ← Nat.cast_succ, hn, hn, pow_succ']; rfl
  have bs (j : ZMod p) : π D.σK (b j) = b (-j) := by
    obtain ⟨n, e⟩ := ZMod.natCast_zmod_surjective (-j)
    obtain rfl := neg_eq_iff_eq_neg.2 e
    clear e
    induction n with
    | zero => simpa using hb0
    | succ n ih =>
      rw [← e3, Module.End.mul_apply, Module.End.mul_apply, br, show (1 + -((n + 1 : ℕ) : ZMod p)) = -n by push_cast; ring, ih, br]
      congr 1; push_cast; ring
  have key (g : D.GK) (f : ZMod p → ZMod p) (hf : Function.Injective f) (h : ∀ j, π g (b j) = b (f j)) (v : V) (j : ZMod p) :
      b.repr (ρ g v) (f j) = b.repr v j := by
    rw [← hπ]
    exact LinearMap.congr_fun (b.ext (f₁ := b.coord (f j) ∘ₗ π g) (f₂ := b.coord j) fun i => by
      simp [h, Finsupp.single_apply, hf.eq_iff]) v
  exact ⟨b.equivFun.restrictScalars A, key r _ (add_right_injective 1) br, key _ _ neg_injective bs⟩

end ArtinSoluble.R.Iota
