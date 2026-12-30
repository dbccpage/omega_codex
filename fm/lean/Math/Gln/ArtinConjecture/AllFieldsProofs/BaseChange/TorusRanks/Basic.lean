import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusComponentRanks
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {A : Type} [CommRing A]
  {ψ ξ η : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n : ℕ}

theorem part_single (v : S.primes) (h : S.H) : S.part {v} h = S.incl v.1 (S.proj v h) := S.ext_proj fun u => by
  by_cases e : u = v
  · subst e
    rw [S.proj_part, if_pos (Set.mem_singleton _), S.proj_incl]
  · rw [S.proj_part, if_neg (show u ∉ ({v} : Set S.primes) from e), S.proj_incl_of_ne fun k => e (Subtype.ext k)]

theorem exists_compHom {η : F.G → A} (h : η ∈ S.homs A) : ∃ f : S.LevelClassGroup →* Multiplicative A,
    (∀ g, η g = (f (S.toCl g)).toAdd) ∧ ∀ v a, comp S η v a = (f (S.art (S.part {v} a))).toAdd := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  exact ⟨f, hf, fun v a => by rw [comp, hf, S.toCl_out]⟩

theorem comp_mul' {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) (a b : S.H) :
    comp S η v (a * b) = comp S η v a + comp S η v b := by
  obtain ⟨f, -, hc⟩ := exists_compHom h
  simp only [hc, map_mul, toAdd_mul]

theorem comp_one {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) : comp S η v 1 = 0 := by
  obtain ⟨f, -, hc⟩ := exists_compHom h
  simp only [hc, map_one, toAdd_one]

theorem comp_inv {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) (a : S.H) : comp S η v a⁻¹ = - comp S η v a := by
  obtain ⟨f, -, hc⟩ := exists_compHom h
  simp only [hc, map_inv, toAdd_inv]

theorem comp_of_proj {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) (a : S.H) (g : F.G) (hg : ↑g ∈ v.1.place.D)
    (e : S.proj v a = cl _ _ (g : 𝔾 p)) : comp S η v a = η g := by
  obtain ⟨f, hf, hc⟩ := exists_compHom h
  rw [hc, part_single, e, ← S.loc_place, S.artin_loc (S.mem_primes.1 v.2) g hg, ← hf]

theorem comp_loc' {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) {w : Place p} {g : F.G} (hg : ↑g ∈ w.D)
    [Decidable (v.1 = F.prime w)] : comp S η v (S.loc w g) = if v.1 = F.prime w then η g else 0 := by
  obtain ⟨f, hf, hc⟩ := exists_compHom h
  rw [hc]
  split_ifs with e
  · have hw : w ∈ S := S.prime_mem_primes.1 (e ▸ v.2)
    have : S.part {v} (S.loc w g) = S.loc w g := S.ext_proj fun u => by
      rw [S.proj_part]
      split_ifs with k
      · rfl
      · rw [Lev.loc, S.proj_incl_of_ne fun k' => k (Subtype.ext (k'.trans e.symm))]
    rw [this, S.artin_loc hw g hg, ← hf]
  · rw [part_single, Lev.loc, S.proj_incl_of_ne e, map_one, map_one, map_one, toAdd_one]

theorem continuous_comp {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (v : S.primes) :
    Continuous fun a : S.H => comp S η v a := by
  obtain ⟨f, -, hc⟩ := exists_compHom h
  exact (continuous_toAdd.comp ((IsFiniteZpModule.continuous (G := S.LevelClassGroup) f).comp
    (S.art.continuous.comp (S.part {v}).continuous))).congr fun a => (hc v a).symm

theorem exists_seen' (h : ψ ∈ S.homs ℤ_[p]) (w₀ : Place p) (N : ℕ) :
    ∃ A : Subgroup (S.Tor (N + 1)), ↑A = seen S ψ w₀ N ∧ IsClosed (A : Set (S.Tor (N + 1))) := by
  refine ⟨{ carrier := seen S ψ w₀ N, one_mem' := ?_, mul_mem' := ?_, inv_mem' := ?_ }, rfl, ?_⟩
  · exact @fun a b ha hb i v => (ha i v).elim (fun ea => (hb i v).elim
      (fun eb => Or.inl (by rw [Pi.mul_apply, comp_mul' h, ea, eb, add_zero])) Or.inr) Or.inr
  · exact fun i v => Or.inl (comp_one h v)
  · exact @fun a ha i v => (ha i v).imp_left fun e => by rw [Pi.inv_apply, comp_inv h, e, neg_zero]
  · show IsClosed (seen S ψ w₀ N)
    simp only [seen, Set.ofPred_forall, Set.ofPred_or]
    exact isClosed_iInter fun i => isClosed_iInter fun v =>
      (isClosed_eq ((continuous_comp h v).comp (continuous_apply i)) continuous_const).union isClosed_const

variable (h : IsTwin S ψ ξ) (l : IsLayer ψ n ψ')
include h

theorem exists_zero_coord (v : S.primes) (a b : ℤ_[p]) (hv : ¬ Van ψ v.1.place) :
    ∃ g : F.G, ↑g ∈ v.1.place.D ∧ ψ g = a ∧ ξ g = b := h.onto _ (S.mem_primes.1 v.2) hv a b

theorem surjective_psi : Function.Surjective ψ := fun a => by
  obtain ⟨w, hw, -, hv⟩ := h.v₀
  obtain ⟨g, -, e, -⟩ := h.onto w hw hv a 0
  exact ⟨g, e⟩

theorem seen_mul' (w₀ : Place p) {N : ℕ} (t : S.Tor (N + 1)) :
    ∃ a ∈ seen S ψ w₀ N, ∃ b ∈ seen S (ψ + ξ) w₀ N, t = a * b := by
  have hs : ψ + ξ ∈ S.homs ℤ_[p] := add_mem h.hom h.hom'
  have key : ∀ (i : Fin (N + 1)) (v : S.primes), ∃ g : F.G, ↑g ∈ v.1.place.D ∧ ψ g = 0 ∧ ξ g = comp S (ψ + ξ) v (t i) := by
    intro i v
    by_cases hv : Van ψ v.1.place
    · obtain ⟨a, ha⟩ := toCl_surjective _ _ (S.proj v (t i))
      have e : comp S (ψ + ξ) v (t i) = (ψ + ξ) ⟨(a : 𝔾 p), a.2.2⟩ :=
        comp_of_proj hs v (t i) ⟨(a : 𝔾 p), a.2.2⟩ a.2.1 (ha.symm.trans (cl_coe a).symm)
      refine ⟨⟨(a : 𝔾 p), a.2.2⟩, a.2.1, hv _ a.2.1, ?_⟩
      rw [e, Pi.add_apply, hv _ a.2.1, zero_add]
    · exact exists_zero_coord h v 0 _ hv
  choose g hg h0 h1 using key
  let a : S.Tor (N + 1) := fun i v => cl _ _ (g i v : 𝔾 p)
  refine ⟨a, fun i v => Or.inl ?_, t / a, fun i v => Or.inl ?_, (mul_div_cancel a t).symm⟩
  · rw [comp_of_proj h.hom v (a i) (g i v) (hg i v) rfl, h0]
  · rw [Pi.div_apply, div_eq_mul_inv, comp_mul' hs, comp_inv hs, comp_of_proj hs v (a i) (g i v) (hg i v) rfl,
      Pi.add_apply, h0, h1, zero_add, add_neg_cancel]

include l

theorem nrm_le_range' : nrm S ψ ⊆ Set.range ((S.above l.le).mapH S l.le) := by
  intro a ha
  obtain ⟨x, hx, e⟩ := S.exists_prod_loc a
  have key : ∀ v : S.primes, S.loc v.1.place (x v) ∈ ((S.above l.le).mapH S l.le).toMonoidHom.range := by
    intro v
    have pe : S.proj v a = cl _ _ (x v) := by
      rw [e, map_prod, Fintype.prod_eq_single v fun u ne => ?_, S.loc_place, S.proj_incl]
      rw [S.loc_place, S.proj_incl_of_ne fun k => ne (Subtype.ext k).symm]
    have z : ψ ⟨x v, (hx v).2⟩ = 0 := (comp_of_proj h.hom v a ⟨x v, (hx v).2⟩ (hx v).1 pe).symm.trans (ha v)
    have m : x v ∈ F'.G := (l.mem_iff ⟨x v, (hx v).2⟩).2 (by rw [z]; exact dvd_zero _)
    exact ⟨(S.above l.le).loc v.1.place (x v), (S.above l.le).levelNormHom_loc S l.le (S.mem_primes.1 v.2) m⟩
  rw [e]
  exact Subgroup.prod_mem _ fun v _ => key v

theorem torsion_le_range' {N : ℕ} {t : S.Tor N} (ht : IsOfFinOrder t) :
    t ∈ Set.range ((S.above l.le).toTor S N l.le) := by
  have key : ∀ i, t i ∈ Set.range ((S.above l.le).mapH S l.le) := by
    refine fun i => nrm_le_range' h l fun v => ?_
    obtain ⟨f, -, hc⟩ := exists_compHom h.hom
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    have : f (S.art (S.part {v} (t i ^ m))) = 1 := by
      rw [show t i ^ m = 1 from congrFun e i, map_one, map_one, map_one]
    rw [map_pow, map_pow, map_pow] at this
    have := congrArg Multiplicative.toAdd this
    rw [toAdd_pow, toAdd_one, ← hc, smul_eq_zero] at this
    exact this.resolve_left hm.ne'
  choose a ha using key
  exact ⟨a, funext ha⟩

theorem seen_le' {N : ℕ} {w₀ : Place p} (hw : w₀ ∈ S) (hd : w₀.IsDeep F.G) (hv : ¬ Van ψ w₀) {t : S.Tor (N + 1)}
    (ht : t ∈ seen S ψ w₀ N) : ∃ a, ∃ b ∈ lam S ψ w₀ N, t = (S.above l.le).toTor S _ l.le a * b := by
  classical
  let v₀ : S.primes := ⟨F.prime w₀, S.prime_mem_primes.2 hw⟩
  obtain ⟨g, hg, hgψ, -⟩ := h.onto w₀ hw hv (comp S ψ v₀ (t 0)) 0
  let b : S.Tor (N + 1) := S.emb 0 (S.loc w₀ g)
  have key : ∀ i, t i / b i ∈ Set.range ((S.above l.le).mapH S l.le) := by
    refine fun i => nrm_le_range' h l fun v => ?_
    rw [div_eq_mul_inv, comp_mul' h.hom, comp_inv h.hom]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [show b 0 = S.loc w₀ g from Pi.mulSingle_eq_same (M := fun _ : Fin (N + 1) => S.H) 0 _, comp_loc' h.hom v hg]
      split_ifs with e
      · obtain rfl : v = v₀ := Subtype.ext e
        rw [hgψ, add_neg_cancel]
      · rw [(ht 0 v).resolve_right fun k => e k.2, neg_zero, add_zero]
    · rw [show b i = 1 from Pi.mulSingle_eq_of_ne (M := fun _ : Fin (N + 1) => S.H) hi _, comp_one h.hom,
        (ht i v).resolve_right fun k => hi k.1, neg_zero, add_zero]
  choose a ha using key
  refine ⟨a, b, ⟨0, w₀, g, rfl, hd, hv, Or.inr ⟨rfl, rfl⟩⟩, funext fun i => ?_⟩
  exact (div_eq_iff_eq_mul.1 (ha i).symm)

theorem relIndex_eq : F'.G.relIndex F.G = p ^ n := by
  let q : ℤ_[p] →+* ZMod (p ^ n) := PadicInt.toZModPow n
  let f : F.G →* Multiplicative (ZMod (p ^ n)) := .mk' (fun g => .ofAdd (q (ψ g))) fun a b => by rw [h.hom.1, map_add, ofAdd_add]
  have hk : F'.G.subgroupOf F.G = f.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, l.mem_iff, MonoidHom.mem_ker, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact (Equiv.apply_eq_iff_eq Multiplicative.ofAdd (x := q (ψ g)) (y := 0)).symm
  have hf : Function.Surjective f := fun c => by
    obtain ⟨a, ha⟩ := ZMod.ringHom_surjective q c.toAdd
    obtain ⟨g, rfl⟩ := surjective_psi h a
    exact ⟨g, congrArg Multiplicative.ofAdd ha⟩
  rw [Subgroup.relIndex, hk, Subgroup.index_ker, f.range_eq_top_of_surjective hf, Subgroup.card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)

theorem van_layer {w : Place p} (hw : w ∈ S) : Van ψ' w ↔ Van ψ w := by
  refine ⟨fun k => ?_, fun k g hg => ?_⟩
  · by_contra hv
    obtain ⟨g, hg, e, -⟩ := h.onto w hw hv ((p : ℤ_[p]) ^ n) 0
    have m : (g : 𝔾 p) ∈ F'.G := (l.mem_iff g).2 (by rw [e])
    have := l.eq ⟨g, m⟩
    rw [k ⟨g, m⟩ hg, mul_zero] at this
    exact pow_ne_zero n (Nat.cast_ne_zero.2 (NeZero.ne p)) (e.symm.trans this.symm)
  · have := l.eq g
    rw [k (Fld.res l.le g) hg] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero n (Nat.cast_ne_zero.2 (NeZero.ne p)))

omit h in
theorem split_le {w : Place p} (hv : Van ψ w) : w.D ⊓ F.G ≤ F'.G := fun g hg =>
  (l.mem_iff ⟨g, hg.2⟩).2 (by rw [hv ⟨g, hg.2⟩ hg.1]; exact dvd_zero _)

theorem deep_layer {w : Place p} (hw : w ∈ S) : w.IsDeep F'.G ↔ w.IsDeep F.G := by
  refine ⟨fun d => ?_, fun d => ⟨d.1, (inf_le_inf_left _ l.le).trans d.2⟩⟩
  rcases h.shallow w hw with k | k | k
  · exact ⟨d.1, (le_inf inf_le_left (split_le l k)).trans d.2⟩
  · exact absurd ⟨p, k⟩ d.1
  · exact k

omit l in
theorem van_smul {w : Place p} {g : 𝔾 p} (hg : g ∈ F.G) : Van ψ (g • w) ↔ Van ψ w := by
  have key : ∀ (g : 𝔾 p), g ∈ F.G → ∀ w : Place p, Van ψ w → Van ψ (g • w) := fun g hg w k x hx => by
    have conj : ∀ a b : F.G, ψ (a * b * a⁻¹) = ψ b := fun a b => by
      have i : ψ a⁻¹ = - ψ a := by
        have := h.hom.1 a a⁻¹
        rw [mul_inv_cancel] at this
        have o := h.hom.1 1 1
        rw [mul_one, left_eq_add] at o
        rw [o] at this
        linear_combination -this
      rw [h.hom.1, h.hom.1, i]; ring
    let gg : F.G := ⟨g, hg⟩
    rw [← conj gg⁻¹ x]
    refine k _ ?_
    rw [← Place.conj_mem_D_smul (g := g)]
    convert hx using 1
    simp [gg, mul_assoc]
  exact ⟨fun k => by simpa using key g⁻¹ (inv_mem hg) _ k, key g hg w⟩

open Classical in
theorem ranks' : splitRank (S.above l.le) ψ' = p ^ n * splitRank S ψ ∧ inertRank (S.above l.le) ψ' = inertRank S ψ := by
  have hd : F'.d = p ^ n * F.d := by
    rw [Fld.d, Fld.d, ← Subgroup.relIndex_mul_relIndex F'.G F.G E.E l.le F.le, relIndex_eq h l]
  have key : ∀ u : F'.Prime, u.place ∈ S →
      (u.place.IsDeep F'.G ↔ (F.prime u.place).place.IsDeep F.G) ∧ (Van ψ' u.place ↔ Van ψ (F.prime u.place).place) := by
    intro u hu
    rw [deep_layer h l hu, van_layer h l hu, ← F.mover_smul u.place, van_smul h (F.mover_mem _)]
    exact ⟨⟨fun d => d.smul (F.mover_mem _), fun d => by simpa using d.smul (inv_mem (F.mover_mem u.place))⟩, Iff.rfl⟩
  have up : ∀ (v : F.Prime) (w : Place p), F.prime w = v ↔ w ∈ v.place.prime F.G := fun v w => by
    conv_lhs => rw [← F.prime_place v]
    exact F.prime_eq_iff
  constructor
  · rw [splitRank, splitRank, hd, Nat.mul_add, Finset.card_eq_sum_card_fiberwise
      (f := fun u : F'.Prime => F.prime u.place) (t := {v ∈ S.primes | v.place.IsDeep F.G ∧ Van ψ v.place})
      (fun u hu => ?_), add_right_inj]
    · refine (Finset.sum_congr rfl fun v hv => ?_).trans (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm])
      obtain ⟨hvS, hvd, hvv⟩ := Finset.mem_filter.1 hv
      set s := Finset.filter (fun u : F'.Prime => F.prime u.place = v)
        {u ∈ (S.above l.le).primes | u.place.IsDeep F'.G ∧ Van ψ' u.place} with hs
      have reps : IsReps F'.G (v.place.prime F.G) fun u : s => u.1.place := by
        refine ⟨fun u => (up v _).1 (Finset.mem_filter.1 u.2).2, fun w hw => ?_, fun i j g hg e => ?_⟩
        · obtain rfl := (up v w).2 hw
          have hm : (F'.prime w).place ∈ S := by
            rw [← F'.mover_smul, S.smul_mem_iff (l.le (F'.mover_mem w))]
            exact S.prime_mem_primes.1 hvS
          have he : F.prime (F'.prime w).place = F.prime w := by
            rw [← F'.mover_smul, F.prime_smul (l.le (F'.mover_mem w))]
          refine ⟨⟨F'.prime w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(S.above l.le).mem_primes.2 hm, ?_, ?_⟩, he⟩⟩,
            F'.prime_eq_iff.1 (F'.prime_place _).symm⟩
          · rw [(key _ hm).1, he]; exact hvd
          · rw [(key _ hm).2, he]; exact hvv
        · exact Subtype.ext (by simpa only [F'.prime_smul hg, prime_place] using congrArg F'.prime e)
      have := IsReps.sum_relIndex (L := F'.K) (K := F.G) l.le reps
      rw [Finset.sum_congr rfl fun u _ => show F'.K.toSubgroup.relIndex (u.1.place.D ⊓ F.G) = 1 from ?_] at this
      · simpa using this.trans (relIndex_eq h l)
      · refine Subgroup.relIndex_eq_one.2 (split_le l ?_)
        obtain ⟨g, hg, e⟩ := (up v _).1 (Finset.mem_filter.1 u.2).2
        rw [← e]
        exact (van_smul h hg).2 hvv
    · obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.1 hu
      have hm : u.place ∈ S := (S.above l.le).mem_primes.1 hu1
      exact Finset.mem_filter.2 ⟨S.prime_mem_primes.2 hm, (key u hm).1.1 hu2, (key u hm).2.1 hu3⟩
  · rw [inertRank, inertRank]
    refine Finset.card_bij (fun u _ => F.prime u.place) (fun u hu => ?_) (fun u hu u' hu' e => ?_) fun v hv => ?_
    · obtain ⟨hu1, hu2, hu3⟩ := Finset.mem_filter.1 hu
      have hm : u.place ∈ S := (S.above l.le).mem_primes.1 hu1
      exact Finset.mem_filter.2 ⟨S.prime_mem_primes.2 hm, (key u hm).1.1 hu2, fun k => hu3 ((key u hm).2.2 k)⟩
    · obtain ⟨hu1, -, hu3⟩ := Finset.mem_filter.1 hu
      have hm : u.place ∈ S := (S.above l.le).mem_primes.1 hu1
      obtain ⟨g, hg, eg⟩ := F.prime_eq_iff.1 e.symm
      obtain ⟨y, hy, ey, -⟩ := h.onto _ hm (fun k => hu3 ((van_layer h l hm).2 k)) (- ψ ⟨g, hg⟩) 0
      have m : g * (y : 𝔾 p) ∈ F'.G := (l.mem_iff (⟨g, hg⟩ * y)).2 (by rw [h.hom.1, ey, add_neg_cancel]; exact dvd_zero _)
      have e' : (g * (y : 𝔾 p)) • u.place = u'.place := by rw [mul_smul, Place.mem_D.1 hy, eg]
      rw [← F'.prime_place u, ← F'.prime_place u', ← e', F'.prime_smul m]
    · obtain ⟨hv1, hv2, hv3⟩ := Finset.mem_filter.1 hv
      have hm0 : v.place ∈ S := S.mem_primes.1 hv1
      have hm : (F'.prime v.place).place ∈ S := by
        rw [← F'.mover_smul, S.smul_mem_iff (l.le (F'.mover_mem _))]; exact hm0
      have he : F.prime (F'.prime v.place).place = v := by
        rw [← F'.mover_smul, F.prime_smul (l.le (F'.mover_mem _)), F.prime_place]
      refine ⟨F'.prime v.place, Finset.mem_filter.2 ⟨(S.above l.le).mem_primes.2 hm, ?_, ?_⟩, he⟩
      · rw [(key _ hm).1, he]; exact hv2
      · rw [(key _ hm).2, he]; exact hv3

end ArtinAllFieldsProofs.TorusComponentRanks
