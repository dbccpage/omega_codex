import Gln.ArtinConjecture.AllFields.Lifts.Twists.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleMonotone
noncomputable section
namespace ArtinAllFields.GaloisLifts.EnlargementTwists
open ArtinSoluble Fld BaseChange₃.UnitsAndCharacters Function
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F L : Fld E} {m : ℕ} {Γ : Subgroup (𝔾 p)} {S T T' : F.Lev} {w : Place p}

namespace Aux
def cyc : F.G → ℤ_[p] := F.exists_cyc.choose
variable {g x : F.G}

theorem cyc_mem (S : F.Lev) : cyc ∈ S.homs ℤ_[p] := F.exists_cyc.choose_spec.1 S
theorem cyclotomic_mem_supportedChains : cyc ∈ Ch F.G ℤ_[p] := (cyc_mem (Gal.wildLev F)).1
theorem cyc_cont : Continuous (cyc (F := F)) := ((Lev.mem_homs_padic _).1 (cyc_mem (Gal.wildLev F))).2.1
theorem cyc_surj : Surjective (cyc (F := F)) := F.exists_cyc.choose_spec.2.1
theorem cyc_zero : cyc g = 0 ↔ eps p g = 1 := F.exists_cyc.choose_spec.2.2.2.1 g
theorem cyc_σ (g : F.G) : rd p (cyc g) = F.σ g := (ringHom_apply_eq_rd _ _).symm.trans (F.exists_cyc.choose_spec.2.2.1 g)
theorem frobenius_property : F.σ ∈ Ch F.G (ZMod p) := (Gal.wildLev F).σ_mem.1
theorem cyc_eq : cyc g = cyc x ↔ eps p g = eps p x := by rw [← sub_eq_zero, ← additiveCharacter_div cyclotomic_mem_supportedChains, cyc_zero]; simp [div_eq_one]

theorem cyc_unit (h : F.σ g ≠ 0) : IsUnit (cyc g) := by
  rwa [← cyc_σ, Ne, rd_eq_zero_iff_dvd, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not] at h

theorem dvd_cyc : (p : ℤ_[p]) ^ m ∣ cyc g ↔ (p : ℤ_[p]) ^ m ∣ F.dε g := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have one : (p : ℤ_[p]) ∣ cyc g ↔ (p : ℤ_[p]) ∣ F.dε g := by rw [← rd_eq_zero_iff_dvd, ← rd_eq_zero_iff_dvd, cyc_σ, Fld.σ, ringHom_apply_eq_rd]
    rw [pow_succ']
    obtain ⟨a, e⟩ | no := em ((p : ℤ_[p]) ∣ cyc g); swap
    · exact iff_of_false (mt dvd_of_mul_right_dvd no) (mt dvd_of_mul_right_dvd (mt one.2 no))
    obtain ⟨x, rfl⟩ := cyc_surj (F := F) a
    have k : F.ε g = F.ε (x ^ p) := (cyc_eq (g := g) (x := x ^ p)).1 (e.trans (additiveCharacter_pow cyclotomic_mem_supportedChains x p).symm)
    obtain ⟨n, pos, hq⟩ := F.q_spec
    obtain ⟨y, hy⟩ := OnePow.nat_pow (p := p) (q := (F.q : ℤ_[p]) * F.dε x) F.odd (.mul_right (by rw [hq, Nat.cast_pow]; exact dvd_pow_self _ pos.ne') _) p
    rw [map_pow, Units.ext_iff, Units.val_pow_eq_pow_val, F.ε_eq, F.ε_eq, hy, add_right_inj] at k
    have k : F.dε g = p * (F.dε x * (1 + p * y)) := mul_left_cancel₀ F.cast_q_ne_zero (by rw [k]; ring)
    have u : IsUnit (1 + p * y) := by
      simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (p * -y) (mul_mem_nonunits_left PadicInt.p_nonunit)
    rw [e, k, mul_dvd_mul_iff_left (NeZero.ne _), mul_dvd_mul_iff_left (NeZero.ne _), u.dvd_mul_right, ih]

theorem delta_iff : Delta F w m ↔ ∀ g : F.G, ↑g ∈ w.D → (p : ℤ_[p]) ^ m ∣ cyc g := by
  have this (g : F.G) : (p : ℤ_[p]) ^ m ∣ cyc g ↔ (F.q * p ^ m : ℤ_[p]) ∣ F.ε g - 1 := by
    rw [F.ε_eq, add_sub_cancel_left, mul_dvd_mul_iff_left F.cast_q_ne_zero, dvd_cyc]
  exact ⟨fun h g m => (this g).2 (h g ⟨m, g.2⟩), fun h g m => (this ⟨g, m.2⟩).1 (h _ m.1)⟩

theorem cyc_onto {H : Subgroup (𝔾 p)} (c : IsClosed (H : Set (𝔾 p))) (m : ↑x ∈ H) {a} (d : cyc x ∣ a) : ∃ g : F.G, ↑g ∈ H ∧ cyc g = a := by
  obtain ⟨a, rfl⟩ := d
  exact PadicInt.denseRange_natCast.induction_on a (((c.preimage continuous_subtype_val).isCompact.image (cyc_cont (F := F))).isClosed.preimage
    (continuous_const_mul (cyc x))) fun n => ⟨x ^ n, pow_mem m n, by rw [additiveCharacter_pow cyclotomic_mem_supportedChains, mul_comm]⟩

theorem exists_pow (N : LimitField p) (g : 𝔾 p) : ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ N :=
  (N.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g).imp fun _ h => ⟨h.1.ne', h.2.2⟩

theorem deep_of (h : w.IsDeep L.G) : w.IsDeep F.G := ⟨h.1, fun g m => (exists_pow L.K g).elim fun n k => (cyc_zero (g := ⟨g, m.2⟩)).1 (by
  have := (cyc_zero (F := F) (g := ⟨g, m.2⟩ ^ n)).2 (h.2 ⟨pow_mem m.1 n, k.2⟩)
  rw [additiveCharacter_pow cyclotomic_mem_supportedChains] at this; simpa [k.1] using this)⟩

theorem cyc_tors (m : ↑g ∈ w.D) (o : IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g)) : cyc g = 0 := by
  obtain ⟨f, e⟩ := (Lev.mem_homs_iff _).1 (cyc_mem (Gal.wildLev F))
  have : IsOfFinOrder (Cl.map inf_le_right (Set.subset_univ (Gal.wildLev F).set) (cl (w.D ⊓ F.G) Set.univ g)) := MonoidHom.isOfFinOrder _ o
  rw [Cl.map_cl _ _ (Subgroup.mem_inf.2 ⟨m, g.2⟩), cl_coe] at this
  rw [e, (f.isOfFinOrder this).eq_one']; rfl

theorem tors_of (l : L ≤ F) {g} (m : g ∈ w.D ⊓ L.G) (o : IsOfFinOrder (cl (w.D ⊓ L.G) Set.univ g)) : IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) := by
  rw [← Cl.map_cl (inf_le_inf_left w.D (show L.G ≤ F.G from l)) subset_rfl m]; exact MonoidHom.isOfFinOrder _ o

theorem mem_homs {N : ℕ} [PP p N] {η : F.G → ZMod N} : η ∈ S.homs _ ↔ η ∈ Ch F.G _ ∧ Continuous η ∧ ∀ w ∉ S, Unr η w := S.mem_homs_iff_continuous inferInstance

theorem map_homs {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {η} (h : η ∈ S.homs A) : (fun g => f (η g)) ∈ S.homs B :=
  ⟨by simp [h.1], fun g m => by simp [h.2 g m]⟩

theorem exists_ker {N : ℕ} [PP p N] {η : F.G → ZMod N} (h : η ∈ S.homs _) : ∃ N ≤ F.K, ∀ g : F.G, ↑g ∈ N ↔ η g = 0 :=
  ⟨⟨(additiveCharacterHom h.1).ker.map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {0}).preimage (mem_homs.1 h).2.1)⟩,
    Subgroup.map_subtype_le (additiveCharacterHom h.1).ker, fun _ => Subgroup.mem_map_iff_mem F.G.subtype_injective⟩

theorem clKer_res (l : L ≤ F) {g : L.G} (h : g ∈ clKer L.G S.set) : Fld.res l g ∈ clKer F.G S.set := by
  convert conj_mem_clKer_of (K := F.G) (S := S.set) 1 (fun x m => by rw [inv_one, mul_one, one_mul]; exact l m) (by simp) g h
  simp; rfl

theorem isKer_of {N : LimitField p} (le : N ≤ F.K) (lev : ∀ g ∈ clKer F.G S.set, ↑g ∈ N) (deep : ∀ w ∈ S, w.IsDeep F.G → w.D ⊓ F.G ≤ N)
    (wild : ∀ w ∈ pPlaces p, (∃ x : F.G, ↑x ∈ w.D ⊓ N ∧ F.σ x ≠ 0) ∧ ∀ g : F.G, ∃ d : F.G, ↑d ∈ w.D ∧ ↑(d⁻¹ * g) ∈ N)
    (tors : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ↑g ∈ N) : IsKer (kerEps N) S := by
  refine ⟨⟨N, rfl⟩, fun _ h => le h.1, fun g h => ⟨lev g h, S.has_ε g h⟩, fun w h g m => ?_,
    fun w h g m o => ⟨tors w h ⟨g, m.2⟩ m.1 o, (cyc_zero (F := F) (g := ⟨g, m.2⟩)).1 (cyc_tors (g := ⟨g, m.2⟩) m.1 o)⟩, fun w m d => le_inf (deep w m d) d.2⟩
  obtain ⟨⟨x, mx, s⟩, k⟩ := wild w h
  obtain ⟨d, md, k⟩ := k ⟨g, m⟩
  obtain ⟨y, my, e⟩ := cyc_onto (H := w.D ⊓ N) (w.isClosed_D.inter N.isClosed) mx (a := cyc (d⁻¹ * ⟨g, m⟩)) (cyc_unit s).dvd
  refine ⟨d * y, mul_mem md my.1, ?_⟩
  rw [mul_inv_rev, mul_assoc]
  exact ⟨N.toSubgroup.mul_mem (inv_mem my.2) k, mem_epsKer.2 (by rw [map_mul, map_inv, cyc_eq.1 e]; exact inv_mul_cancel _)⟩
end Aux
open Aux

theorem delta_zero : Delta F w 0 := delta_iff.2 (by simp)

theorem Adds.refl : Adds Γ S S := ⟨.refl _, fun _ a b => (b a).elim⟩
theorem Adds.trans (a : Adds Γ S T) (b : Adds Γ T T') : Adds Γ S T' := ⟨a.1.trans b.1, fun w m n => (em (w ∈ T)).elim (a.2 w · n) (b.2 w m)⟩
theorem Adds.above (a : Adds Γ S T) (l : L ≤ F) : Adds Γ (S.above l) (T.above l) := ⟨⟨fun _ m => a.le m, fun w m n => deep_of (a.deep w m n)⟩, a.2⟩
theorem Adds.sup (a : Adds Γ S T) (l : S ≤ T') : Adds Γ T' (T' ⊔ T) :=
  ⟨⟨le_sup_left, fun w m n => a.deep w (Or.resolve_left m n) (mt (l ·) n)⟩, fun w m n => a.2 w (Or.resolve_left m n) (mt (l ·) n)⟩

theorem isKer_eps (f1 : F.F1) (S : F.Lev) : IsKer (kerEps F.K) S := isKer_of le_rfl (fun g _ => g.2) (fun _ _ _ => inf_le_right)
  (fun w h => ⟨(f1 w h).imp fun x h => ⟨⟨h.1, x.2⟩, h.2⟩, fun _ => ⟨1, one_mem _, Subtype.prop _⟩⟩) fun _ _ g _ _ => g.2

theorem IsKer.le_eps (h : IsKer Γ S) : Γ ≤ kerEps F.K := le_inf h.le (h.eq.elim fun _ e => e.trans_le inf_le_right)
theorem isClosed_kerEps (N : LimitField p) : IsClosed (kerEps N : Set (𝔾 p)) := N.isClosed.inter (isClosed_singleton.preimage (eps p).continuous)

theorem IsKer.f1 (h : IsKer Γ S) : F.F1 := fun w m => by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 F.σ_ne_zero
  obtain ⟨d, m, k⟩ := h.wild w m g g.2
  refine ⟨g / ⟨_, h.le k⟩, by simpa [div_eq_mul_inv], ?_⟩
  rwa [← cyc_σ, additiveCharacter_div cyclotomic_mem_supportedChains, (cyc_zero (g := ⟨_, h.le k⟩)).2 (h.le_eps k).2, sub_zero, cyc_σ]

theorem IsKer.conj (h : IsKer Γ S) : ∀ g ∈ F.G, ∀ x ∈ Γ, g * x * g⁻¹ ∈ Γ := fun g a x b => (Γ.mul_mem_cancel_right (inv_mem b)).1
  (h.level _ (commutator_le_clKer _ _ (Subgroup.commutator_mem_commutator (g₁ := ⟨g, a⟩) (g₂ := ⟨x, h.le b⟩) trivial trivial)))

theorem IsKer.adds (h : IsKer Γ S) (a : Adds Γ S T) : IsKer Γ T := { h with
  level g m := by simpa using h.level _ (conj_mem_clKer_of 1 (by simp) (fun w m => a.le (by simpa using m)) g m)
  deep w m d := (em (w ∈ S)).elim (h.deep w · d) fun n => inf_le_left.trans (a.2 w m n) }

theorem IsKer.above (h : IsKer Γ S) (l : L ≤ F) (le : Γ ≤ L.G) : IsKer Γ (S.above l) :=
  ⟨h.eq, le, fun _ m => h.level _ (clKer_res l m), fun w m g k => h.wild w m g (l k), fun w m g k o => h.tors w m g ⟨k.1, l k.2⟩ (tors_of l k o),
    fun w m d _ k => h.deep w m (deep_of d) ⟨k.1, l k.2⟩⟩

theorem ample_of (_ : F.F1) (h : S.Ample) (a : ∀ w ∈ S, w.IsDeep F.G → w ∈ T) (b : ∀ w ∈ T, w ∉ S → w.IsDeep F.G) : T.Ample :=
  (h.mono (T := S ⊔ T) ⟨le_sup_left, fun w m n => b w (Or.resolve_left m n) n⟩).anti le_sup_right fun w m d => Or.elim m (a w · d) id

theorem card_torsion (f1 : F.F1) (v : F.Prime) (h : v.place ∈ pPlaces p) : Nat.card (CommGroup.torsion v.H) = F.q := by
  rw [torsion_witness (f1 _ h), Nat.card_zpowers, orderOf_rootOfUnity (not_deep (f1 _ h))]

end ArtinAllFields.GaloisLifts.EnlargementTwists
