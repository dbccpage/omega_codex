import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {x : Pt p R} {r ρ ρ' ε : ℝ}
namespace PerfectoidKunneth
open Finsupp (linearCombination)
variable {α β ι : Type} {k : ℤ} {e : α → AlexanderSpanierDeRhamCochain p R}

theorem IsBasis.closed_comb (b : IsBasis Z k e) (c : α →₀ ℂ_[p]) (r0 : 0 < r) : (small r).Closed Z k (linearCombination _ e c) :=
  Finset.sum_induction _ _ (fun _ _ => Cx.Closed.add) .zero fun a _ => closed_smul (b.closed _ (by positivity) a) r0 (by positivity) (lt_add_one ‖c a‖).le

theorem IsBasis.equiv (b : IsBasis Z k e) (σ : β ≃ α) {e' : β → AlexanderSpanierDeRhamCochain p R} (h : ∀ a, e (σ a) = e' a) : IsBasis Z k e' := by
  have E (c : β →₀ ℂ_[p]) : linearCombination _ e' c = linearCombination _ e (c.mapDomain σ) := by
    rw [Finsupp.linearCombination_mapDomain, ← funext h]; rfl
  refine ⟨fun r r0 a => h a ▸ b.closed r r0 _, fun r r0 c => ?_, fun r r0 ω c => ?_⟩
  · rw [E, b.exact r r0, σ.surjective.forall]; simp
  · simpa only [E] using (Finsupp.mapDomain_surjective σ.surjective).exists.1 (b.span r r0 ω c)

theorem IsBasis.iso (b : IsBasis Z k e) (h : IsIso f Z' Z) (hZ : IsSpace Z) : IsBasis Z' k fun a => AlexanderSpanierDeRhamCochain.map f (e a) := by
  have E (c : α →₀ ℂ_[p]) : linearCombination _ (fun a => AlexanderSpanierDeRhamCochain.map f (e a)) c = AlexanderSpanierDeRhamCochain.map f (linearCombination _ e c) :=
    (Finsupp.apply_linearCombination _ (AlexanderSpanierDeRhamCochain.map f).toLinearMap e c).symm
  refine ⟨fun r r0 a => (bij_iso h hZ r0 k).closed _ (b.closed r r0 a), fun r r0 c => ?_, fun r r0 ω c => ?_⟩
  · rw [E, (bij_iso h hZ r0 k).exact _ (b.closed_comb c r0), b.exact r r0]
  · obtain ⟨φ, cl, u⟩ := (bij_iso h hZ r0 k).surj ω c
    obtain ⟨c, v⟩ := b.span r r0 φ cl
    have := u.add (((bij_iso h hZ r0 k).exact _ (cl.sub (b.closed_comb c r0))).2 v)
    exact ⟨c, by rwa [map_sub, sub_add_sub_cancel, ← E] at this⟩

theorem isBasis_point (φ : R →ₐ[ℂ_[p]] ℂ_[p]) : IsBasis {.of φ} 0 fun _ : Unit => 1 := by
  have E (c : Unit →₀ ℂ_[p]) : linearCombination _ (fun _ => (1 : AlexanderSpanierDeRhamCochain p R)) c = AlexanderSpanierDeRhamCochain.fn (algebraMap _ _ (c ())) := by
    rw [Finsupp.linearCombination_unique, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun r _ _ => ?_, fun r r0 c => ?_, fun r r0 ω c => ?_⟩
  · rw [← map_one AlexanderSpanierDeRhamCochain.fn]; exact closed_fn isCompact_singleton fun _ _ => Val.one.isAnalytic_of_value
  · rw [E, (Val.const _).rep.exact_iff r0 (AlexanderSpanierDeRhamCochain.deg_fn _), norm_algebraMap', Unique.forall_iff]
  · obtain ⟨v, h⟩ := exists_rep c (Set.mem_singleton _)
    obtain ⟨i, n, -⟩ := Pt.exists_liftH φ rfl
    refine ⟨.single () (i v), ?_⟩
    rw [E, (h.sub (Val.const _).rep).exact_iff r0 (sub_mem c.deg (AlexanderSpanierDeRhamCochain.deg_fn _)), ← n]; simpa

def pole (u : S) : AlexanderSpanierDeRhamCochain p S := AlexanderSpanierDeRhamCochain.inv (1 / 2 / 2) u * AlexanderSpanierDeRhamCochain.radialCocycle (1 / 2) u

theorem pole_move {t} (h : IsPerfDisc f t Z' Z) (r0 : 0 < r) (l : ρ ∈ Set.Ioo 0 1) {a : PInvertedNaturals p} (a0 : 0 < a.1) {φ} (c : ∀ r > 0, (small r).Closed Z k φ) :
    (small r).Exact Z' (k + 1) (pole (t a) * AlexanderSpanierDeRhamCochain.map f φ - AlexanderSpanierDeRhamCochain.radialCocycle ρ (t 1) * sum t f ρ (.single (-a.1) φ)) := by
  have P {ρ : ℝ} (l : ρ ∈ Set.Ioo 0 1) : IsPol Z k r ρ (.single (-a.1) φ) := ⟨l.1, l.2,
    fun b m => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m)]; simpa,
    fun b => by rw [Finsupp.single_apply]; split_ifs; exacts [c _ (by have := l.1; positivity), .zero]⟩
  have a1 : (0 : ℝ) < a.1 := Rat.cast_pos.2 a0
  obtain ⟨σ, s, e⟩ : ∃ σ ∈ Set.Ioo (0 : ℝ) 1, σ ^ (a.1 : ℝ) = 1 / 2 :=
    ⟨(1 / 2) ^ (a.1 : ℝ)⁻¹, ⟨by positivity, Real.rpow_lt_one (by simp) (by norm_num) (by positivity)⟩, Real.rpow_inv_rpow (by simp) a1.ne'⟩
  have : pole (t a) * AlexanderSpanierDeRhamCochain.map f φ = AlexanderSpanierDeRhamCochain.radialCocycle σ (t 1) * sum t f σ (.single (-a.1) φ) := by
    rw [sum_of Finsupp.support_single_subset, Finset.sum_singleton, Finsupp.single_eq_same, ← mul_assoc, mono, if_neg (by simpa), Rat.cast_neg, neg_neg, neg_neg,
      ex_coe, pole, ← e, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.fn_comm]
    simp only [AlexanderSpanierDeRhamCochain.radialCocycle, val_char t _ a, Real.rpow_le_rpow_iff (Pt.nonneg _ _) s.1.le a1]
  rw [this]
  rcases le_total ρ σ with u | u
  · exact h.move r0 (P l) u s.2
  · simpa only [neg_sub] using (h.move r0 (P s) u l.2).neg

theorem IsBasis.disc {t} (b : IsBasis Z k e) (h : IsPerfDisc f t Z' Z) :
    IsBasis Z' (k + 1) fun a : {a : PInvertedNaturals p // 0 < a.1} × α => pole (t a.1) * AlexanderSpanierDeRhamCochain.map f (e a.2) := by
  classical
  let j : {a : PInvertedNaturals p // 0 < a.1} ↪ ℚ := ⟨fun a => -a.1.1, fun a b h => Subtype.ext (Subtype.ext (neg_injective h))⟩
  obtain ⟨W, W1, W2, W3⟩ : ∃ W : ({a : PInvertedNaturals p // 0 < a.1} × α →₀ ℂ_[p]) →+ ℚ →₀ AlexanderSpanierDeRhamCochain p R, (∀ c a, W c (j a) = linearCombination _ e (c.curry a)) ∧
      (∀ c, ∀ q ∉ Set.range j, W c q = 0) ∧ ∀ a c, W (.single a c) = .single (j a.1) (c • e a.2) :=
    ⟨(Finsupp.embDomain.addMonoidHom j).comp ((Finsupp.mapRange.addMonoidHom (linearCombination ℂ_[p] e).toAddMonoidHom).comp Finsupp.curryAddEquiv.toAddMonoidHom),
      fun _ _ => Finsupp.embDomain_apply_self .., fun _ => Finsupp.embDomain_notin_range _ _, by simp⟩
  have P {r ρ : ℝ} (r0 : 0 < r) (l : ρ ∈ Set.Ioo 0 1) (c) : IsPol Z k r ρ (W c) := by
    refine ⟨l.1, l.2, fun q m => ?_, fun q => ?_⟩ <;> rcases em (q ∈ Set.range j) with ⟨a, rfl⟩ | n
    · exact ⟨neg_neg_of_pos a.2, (neg_neg a.1.1).symm ▸ a.1.2⟩
    · exact (Finsupp.mem_support_iff.1 m (W2 c q n)).elim
    · rw [W1]; exact b.closed_comb _ (by have := l.1; positivity)
    · rw [W2 c q n]; exact .zero
  have E {r ρ : ℝ} (r0 : 0 < r) (l : ρ ∈ Set.Ioo 0 1) (c) : (small r).Exact Z' (k + 1)
      (linearCombination ℂ_[p] (fun a : {a : PInvertedNaturals p // 0 < a.1} × α => pole (t a.1) * AlexanderSpanierDeRhamCochain.map f (e a.2)) c - AlexanderSpanierDeRhamCochain.radialCocycle ρ (t 1) * sum t f ρ (W c)) := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [W.map_zero, LinearMap.map_zero, mul_zero, sub_self]; exact .zero
    | add c d u v => simpa only [W.map_add, LinearMap.map_add, mul_add, add_sub_add_comm] using u.add v
    | single a c =>
      rw [W3, Finsupp.linearCombination_single, ← mul_smul_comm, ← map_smul]
      exact pole_move h r0 l a.1.2 fun r r0 => by simpa using b.closed_comb (.single a.2 c) r0
  have l : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨fun r r0 a => ?_, fun r r0 c => ?_, fun r r0 η cl => ?_⟩
  · simpa using ((isSoft_small r0.le).closed (E r0 l (.single a 1))).add (h.closed r0 (P r0 l (.single a 1)))
  · rw [exact_congr (E r0 l c), h.exact_iff r0 (P r0 l c)]
    refine ⟨fun H a => (b.exact r r0 (c.curry a.1)).1 (W1 c a.1 ▸ H _) a.2, fun H q => ?_⟩
    rcases em (q ∈ Set.range j) with ⟨a, rfl⟩ | n
    · rw [W1, b.exact r r0]; exact fun i => H (a, i)
    · rw [W2 c q n]; exact .zero
  · obtain ⟨ρ, ω, o, u⟩ := h.exists_pol r0 cl
    obtain ⟨c, -, H⟩ := choose_fs (ω.comapDomain j j.injective.injOn) (P := fun _ φ c => (small r).Exact Z k (φ - linearCombination ℂ_[p] e c))
      (fun _ => by rw [map_zero, sub_self]; exact .zero) fun a => b.span r r0 _ (by simpa using o.mono r0 o.lt.le (j a))
    have o' := P r0 ⟨o.pos, o.lt⟩ c.uncurry
    have := (u.add ((h.exact_iff (ω := ω - W c.uncurry) r0 ⟨o.pos, o.lt, fun q m => (Finset.mem_union.1 (Finsupp.support_sub m)).elim (o.neg q) (o'.neg q),
      fun q => (o.closed q).sub (o'.closed q)⟩).2 fun q => ?_)).sub (E r0 ⟨o.pos, o.lt⟩ c.uncurry)
    · rw [map_sub, mul_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this; exact ⟨_, this⟩
    rw [Finsupp.sub_apply]
    rcases em (q ∈ Set.range j) with ⟨a, rfl⟩ | n
    · rw [W1, Finsupp.curry_uncurry]; exact H a
    · rw [W2 _ q n, Finsupp.notMem_support_iff.1 fun m => n ⟨⟨⟨_, (o.neg q m).2⟩, neg_pos.2 (o.neg q m).1⟩, neg_neg q⟩, sub_self]; exact .zero

variable {t : ι → AddChar (PInvertedNaturals p) S}

theorem prod_snoc {M : Type} [Monoid M] {l : List ι} {i} {F G : ι → M} {a b : M} (h : ∀ j ∈ l, F j = G j) (e : a = G i * b) :
    (l.map F).prod * a = ((l ++ [i]).map G).prod * b := by simp [List.map_congr_left h, e, mul_assoc]

theorem map_pole {T : Type} [CommRing T] [Algebra ℂ_[p] T] (g : S →ₐ[ℂ_[p]] T) (u φ) : AlexanderSpanierDeRhamCochain.map g (pole u * AlexanderSpanierDeRhamCochain.map f φ) = pole (g u) * AlexanderSpanierDeRhamCochain.map (g.comp f) φ := by
  rw [pole, pole, map_mul, map_mul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_inv, AlexanderSpanierDeRhamCochain.map_radialCocycle]

variable (α) in
theorem exists_equiv {l : List ι} {i} (ni : i ∉ l) : ∃ σ : {a : ι → PInvertedNaturals p // (∀ i, 0 < (a i).1) ∧ ∀ j ∉ l ++ [i], a j = 1} × α ≃
    {a : ι → PInvertedNaturals p // (∀ i, 0 < (a i).1) ∧ ∀ j ∉ l, a j = 1} × {a : PInvertedNaturals p // 0 < a.1} × α,
    ∀ a, (∀ j ∈ l, (σ a).1.1 j = a.1.1 j) ∧ (σ a).2.1.1 = a.1.1 i ∧ (σ a).2.2 = a.2 := by
  classical
  exact ⟨⟨fun a => (⟨Function.update a.1.1 i 1, by
      constructor <;> intro j <;> by_cases c : j = i <;> simp +contextual [c, a.1.2.1, a.1.2.2]⟩, ⟨_, a.1.2.1 i⟩, a.2),
    fun a => (⟨Function.update a.1.1 i a.2.1.1, by
      constructor <;> intro j <;> by_cases c : j = i <;> simp +contextual [c, a.1.2.1, a.1.2.2, a.2.1.2]⟩, a.2.2), fun a => by simp,
    fun a => Prod.ext (Subtype.ext (by simp [a.1.2.2 i ni])) (by simp)⟩, fun a => ⟨fun j m => by simp [ne_of_mem_of_not_mem m ni], rfl, rfl⟩⟩

theorem poly_list {l : List ι} (n : l.Nodup) (h : IsPerfPoly f t {i | i ∈ l} Z' Z) :
    (∀ r > 0, ∀ k, (small r).Vanishes Z k → (small r).Vanishes Z' (k + l.length)) ∧ ∀ α k (e : α → AlexanderSpanierDeRhamCochain p R), IsBasis Z k e →
      IsBasis Z' (k + l.length) fun a : {a : ι → PInvertedNaturals p // (∀ i, 0 < (a i).1) ∧ ∀ i ∉ l, a i = 1} × α => (l.map fun i => pole (t i (a.1.1 i))).prod * AlexanderSpanierDeRhamCochain.map f (e a.2) := by
  classical
  induction l using List.reverseRecOn generalizing R with
  | nil =>
    simp only [List.not_mem_nil, Set.setOf_false] at h
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    refine ⟨fun r r0 k v η c => ?_, fun α k e b => (b.iso h.isIso h.base).equiv ⟨Prod.snd, fun a => (⟨1, by simp⟩, a),
      fun a => Prod.ext (Subtype.ext (funext fun i => (a.1.2.2 i (by simp)).symm)) rfl, fun _ => rfl⟩ fun _ => (one_mul _).symm⟩
    obtain ⟨φ, c, e⟩ := (bij_iso h.isIso h.base r0 k).surj η c
    exact (exact_congr e).2 (((bij_iso h.isIso h.base r0 k).exact φ c).2 (v φ c))
  | append_singleton l i ih =>
    obtain ⟨ni, n⟩ : i ∉ l ∧ l.Nodup := List.nodup_cons.1 (List.nodup_append_comm.1 n)
    rw [show {j | j ∈ l ++ [i]} = insert i {j | j ∈ l} by ext; simp [or_comm]] at h
    obtain ⟨T, _, _, f, g, u, W, rfl, eu, D, P⟩ := h.step ni
    obtain ⟨V, B⟩ := ih n P
    simp only [show ∀ k : ℤ, k + (l ++ [i]).length = k + 1 + l.length by simp; omega]
    refine ⟨fun r r0 k v => V r r0 _ (D.vanishes r0 v), fun α k e b => ?_⟩
    obtain ⟨σ, H⟩ := exists_equiv (p := p) α ni
    refine (B _ _ _ (b.disc D)).equiv σ fun a => ?_
    rw [(H a).2.1, (H a).2.2]
    exact prod_snoc (fun j m => by rw [(H a).1 j m]) (by rw [← eu]; exact map_pole ..)
end PerfectoidKunneth

variable {ι α : Type} [Fintype ι] {t : ι → AddChar (PInvertedNaturals p) S} {k : ℤ} (h : IsPerfPoly f t .univ Z' Z)
include h

theorem IsPerfPoly.vanishes_small (r0 : 0 < r) (v : (small r).Vanishes Z k) : (small r).Vanishes Z' (k + Fintype.card ι) := by
  simpa using (PerfectoidKunneth.poly_list (f := f) (t := t) (Z' := Z') Finset.univ.nodup_toList (by simpa)).1 r r0 k v

theorem IsPerfPoly.isBasis {e : α → AlexanderSpanierDeRhamCochain p R} (b : PerfectoidKunneth.IsBasis Z k e) :
    PerfectoidKunneth.IsBasis Z' (k + Fintype.card ι) fun a : Pole p ι × α => AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) (fun i => t i (a.1.e i)) * AlexanderSpanierDeRhamCochain.map f (e a.2) := by
  rw [Fintype.card, ← Finset.length_toList]
  exact ((PerfectoidKunneth.poly_list (f := f) (t := t) Finset.univ.nodup_toList (by simpa)).2 _ _ _ b).equiv
    ⟨fun a => (⟨a.1.e, a.1.2, by simp⟩, a.2), fun a => (⟨a.1.1, a.1.2.1⟩, a.2), fun _ => rfl, fun _ => rfl⟩ fun _ => by
      simp only [Equiv.coe_fn_mk, AlexanderSpanierDeRhamCochain.symbol, AlexanderSpanierDeRhamCochain.prod, PerfectoidKunneth.pole]

end ArtinSoluble.L.BerkovichSpaces
