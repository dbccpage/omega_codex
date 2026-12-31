import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.FamilyCharacter
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem deep_const (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ I : S.primes → Finset (Fin (n + 1)), S.IsFamily I →
    (∀ a ∈ S.U, S.part {v | Wild v.1} a = 1 → diagChr S 𝔶 (S.torusElementOfFamily I a) = 1) → ∀ u v, ¬ Wild u.1 → ¬ Wild v.1 → I u = I v := by
  obtain ⟨S, l⟩ := y.level
  obtain ⟨S', le, ⟨lv, -⟩, l1⟩ := ((far_ge S.2).and (far_isLevel.and far_L1)).exists
  have s : sols O n S' ≤ 𝔶 := (sols_anti le).trans (le_sup_left.trans (le_sup_left.trans l))
  have hp : (p : 𝒰 O D.K n) ∈ 𝔶 := by simpa using l (FlaggedLoci.mem_core (.modp (p : O) trivial IsScal.p_mem))
  obtain ⟨χ, has, e, cl, -⟩ := ClearPoints.exists_chars y.prime s hp fun j => l (FlaggedLoci.mem_core (.zero j trivial))
  refine high_le (((far_ge lv).and (ClearPoints.far_const lv l1 has cl fun v a I J m pos h => ?_)).mono fun T ⟨le, k⟩ I _ h =>
    k I fun a u d => Units.ext ((ClearPoints.diagChr_eq (fun i => (has i).mono le) e _).symm.trans (h a u d)))
  have : (fun i => if i ∈ I then m else 0) = fun i => if i ∈ J then m else 0 := not_not.1 fun ne => (y.indep v a ne).elim fun g ⟨d, x⟩ =>
    x (Ideal.Quotient.eq.1 (by simpa [e, Finset.prod_pow] using congrArg Units.val (h g d)))
  ext i; simpa [pos.ne] using (congrFun this i).congr_left (z := m)

theorem same_of_contributes (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ 𝔰, Btw (Cond.all O n { zero := .univ, modp := True } S) 𝔰 𝔶 →
    ∀ I : S.primes → Finset (Fin (n + 1)), S.IsFamily I →
    (∀ a ∈ S.U, (∀ v : S.primes, v.1.place ∈ D.V → S.part {v} a ∈ S.loc v.1.place '' (v.1.place.I ⊓ D.K.G : Subgroup _)) → diagChr S 𝔰 (S.torusElementOfFamily I a) = 1) →
    ∃ J, (∀ v, ¬ Wild v.1 → I v = J) ∧ (∀ v (h : Wild v.1), SameOn 𝔰 ⟨v.1, h⟩ {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} (I v) J) ∧
      ∀ b, Clear b 𝔶 S 𝔰 → (∀ a ∈ S.U, diagChr S 𝔰 (S.torusElementOfFamily I a) = 1) → ∀ v, I v = J := by
  obtain ⟨w, a, nw, -, mem⟩ := far_frob (A := A) (wildLev D.K) isOpen_univ (by simp) (by simp) ⟨1, trivial, map_one _⟩
  filter_upwards [deep_const y, (mem.and far_L1).filter_mono high_le] with S co ⟨mem, l1⟩ 𝔰 h I fam one
  have eq {r} (e : Cond.Eqn O { zero := .univ, modp := True } (uS O D.K n).toLoc r) : r ∈ 𝔰 := h.ge (Ideal.mem_sup_right e.mem)
  obtain ⟨χ, has, e, -, δ⟩ := ClearPoints.exists_chars h.prime (le_sup_left.trans h.ge) (by simpa using eq (.modp (p : O) trivial IsScal.p_mem)) fun j => eq (.zero j trivial)
  replace δ (v g i) := (δ v g i).trans (Ideal.Quotient.eq.2 (eq (.chr v g i)))
  have off {a} (d : a ∈ ClearPoints.deep S) (v : S.primes) (m : v.1.place ∈ D.V) : S.part {v} a = 1 :=
    (ClearPoints.part_deep d fun u n => iff_of_false (fun (e : u = v) => n (e ▸ ClearPoints.wild_of_V m)) (Set.notMem_empty u)).trans (S.part_empty a)
  have un (v : S.primes) : 1 ∈ S.loc v.1.place '' (v.1.place.I ⊓ D.K.G : Subgroup _) := ⟨1, one_mem _, map_one (S.locHom v.1.place)⟩
  obtain ⟨J, card, dp⟩ : ∃ J : Finset _, (∀ v, (I v).card = J.card) ∧ ∀ v, ¬ Wild v.1 → I v = J := by
    refine ⟨I ⟨w, mem⟩, fun v => fam.elim fun _ e => by rw [e.2.2, e.2.2], fun v n => co I fam (fun a u d => ?_) _ _ n fun x => nw (x.mem _)⟩
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (h.le ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 (one a u fun v m => off d v m ▸ un v)))
  simp only [ClearPoints.diagChr_eq has e, Units.val_eq_one] at one ⊢
  let Ψ := ClearPoints.chr S χ I / ClearPoints.chr S χ fun _ => J
  have Ψd {a} (d : a ∈ ClearPoints.deep S) : Ψ a = 1 := div_eq_one.2 (congrArg (S.sum χ) (funext fun i => ClearPoints.part_deep d fun v n => by simp [dp v n]))
  have Ψu {a} (u : a ∈ S.U) : Ψ a = S.sum χ (S.torusElementOfFamily I a) := div_eq_self.2 ((ClearPoints.chr_apply ..).trans (Finset.prod_eq_one fun i _ => by
    by_cases m : i ∈ J <;> simp [m, S.mem_U.1 u]))
  have Ψl (v : WildPrime D.K) (g : Dec v.1) : Ψ (S.loc v.1.place g.1) = 1 ↔ ∏ i ∈ I ⟨v, v.2.mem S⟩, χ i g = ∏ i ∈ J, χ i g :=
    div_eq_one.trans (Eq.congr (ClearPoints.chr_loc has I ⟨v, _⟩ g.2) (ClearPoints.chr_loc has _ ⟨v, v.2.mem S⟩ g.2))
  have sa (v : WildPrime D.K) (g : Dec v.1) {I J : Finset _} (h : ∏ i ∈ I, χ i g = ∏ i ∈ J, χ i g) : ∏ i ∈ I, (uS O D.K n).δ v g i - ∏ i ∈ J, (uS O D.K n).δ v g i ∈ 𝔰 :=
    Ideal.Quotient.eq.1 (by simpa only [Units.coe_prod, δ, map_prod] using congrArg Units.val h)
  have ar (v : WildPrime D.K) (g : Dec v.1) := S.artin_loc (S.mem_primes.1 (v.2.mem S)) g.1 g.2
  have same (v : WildPrime D.K) : SameOn 𝔰 v {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} (I ⟨v, v.2.mem S⟩) J := by
    refine ⟨card _, fun g m => sa v g ((Ψl v g).1 ?_)⟩
    obtain ⟨a, d, x⟩ := ClearPoints.exists_deep l1 m.2
    have u : S.loc v.1.place g.1 / a ∈ S.U := by rw [S.mem_U, map_div, ar, x, div_self']
    have := (Ψu u).trans (one _ u fun t k => by
      classical
      rw [map_div, off d t k, div_one, ClearPoints.part_loc (S := S) {t} ⟨v.1, v.2.mem S⟩]
      split_ifs with e; exacts [by rw [← show v.1 = t.1 from congrArg Subtype.val (Set.mem_singleton_iff.1 e)]; exact ⟨g.1.1, ⟨m.1, g.1.2⟩, rfl⟩, un t])
    rwa [map_div, Ψd d, div_one] at this
  refine ⟨J, dp, fun v h => same ⟨v, h⟩, fun b c all v => (em (Wild v.1)).elim (fun h => ?_) (dp v)⟩
  suffices ∀ v : WildPrime D.K, I ⟨v, v.2.mem S⟩ = J from this ⟨v, h⟩
  refine fun v => (show ∀ I, I \ J = J \ I → I = J from fun I e => Finset.ext fun i => by
    have := Finset.ext_iff.1 e i; clear * - this; grind) _ (c.sep v _ _ (fun i m n => by simp [c.free v _ _ (same v) i n] at m)
    ⟨Finset.card_sdiff_comm (card _), fun g _ => sa v g (Finset.prod_sdiff_eq_prod_sdiff_iff.2 ((Ψl v g).1 ?_))⟩)
  obtain ⟨v', n, g', ε⟩ := ClearPoints.exists_off g.1
  obtain ⟨a, d, x⟩ := ClearPoints.exists_deep l1 (g := g.1 / g'.1) (by rw [map_div, ε, div_self'])
  have u : S.loc v.1.place g.1 / S.loc v'.1.place g'.1 / a ∈ S.U := by simp only [S.mem_U, map_div, ar, x, div_self']
  have := (Ψu u).trans (all _ u)
  rwa [map_div, Ψd d, div_one, map_div, (Ψl v' g').2 (by rw [Finset.ext fun i => c.free v' _ _ (same v') i (if_neg (n ·.1))]), div_one] at this

end ArtinAllFields.EF.RankInduction₂.Purity₃
