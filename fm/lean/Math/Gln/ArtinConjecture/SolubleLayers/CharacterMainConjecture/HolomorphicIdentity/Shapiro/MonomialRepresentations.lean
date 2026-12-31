import Mathlib
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
variable {k G Γ U M ν : Type} [Field k] [Group G] [Group Γ] [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M] [Fintype ν]

def Acts (H : Subgroup Γ) (ρ : Γ → Module.End k U) : Prop := ∀ a ∈ H, ∀ b ∈ H, ∀ u, ρ (a * b) u = ρ a (ρ b u)
def Coc (H : Subgroup Γ) (ρ : Γ → Module.End k U) (c : Γ → U) : Prop := ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ρ a (c b)

section
variable {H N : Subgroup Γ} {ρ : Γ → Module.End k U} {c : Γ → U}

theorem cores (fin : N.relIndex H ≠ 0) (A : Acts H ρ) (z : Coc H ρ c) (m : U) (e : ∀ g ∈ N, c g = ρ g m - m) :
    ∃ (Q : Type) (_ : Fintype Q) (r : Q → Γ) (o : Q), (∀ q, r q ∈ H) ∧ (∀ q, r q ∈ N ↔ o = q) ∧
      ∀ g ∈ H, (Fintype.card Q : k) • c g = ρ g (∑ q, (ρ (r q) m - c (r q))) - ∑ q, (ρ (r q) m - c (r q)) := by
  have := Subgroup.fintypeOfIndexNeZero fin
  refine ⟨H ⧸ N.subgroupOf H, this, fun q => q.out, (1 : H), fun q => q.out.2, fun q => ?_, fun g hg => ?_⟩
  · conv_rhs => rw [← q.out_eq', QuotientGroup.eq]
    simp [Subgroup.mem_subgroupOf]
  lift g to H using hg
  nth_rw 2 [← (MulAction.bijective g).sum_comp]
  rw [map_sum, ← Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul]
  refine (Finset.sum_eq_card_nsmul fun q _ => ?_).symm
  obtain ⟨u, h⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) (g • q.out)
  rw [MulAction.Quotient.mk_smul_out] at h
  have x := H.mul_mem g.2 q.out.2
  simp [h, A _ x _ u.1.2, z _ x _ u.1.2, e u.1.1 u.2, A _ g.2 _ q.out.2, z _ g.2 _ q.out.2]; abel

theorem trace (fin : N.relIndex H ≠ 0) (A : Acts H ρ) (m : U) (e : ∀ g ∈ N, ρ g m = m) :
    ∃ y, (∀ g ∈ H, ρ g y = y) ∧ (∀ W : Submodule k U, (∀ g ∈ H, ρ g m ∈ W) → y ∈ W) ∧
      ∀ P : U →ₗ[k] M, (∀ g ∈ H, g ∉ N → P (ρ g m) = 0) → P y = P m := by
  obtain ⟨Q, _, r, o, a, b, h⟩ := cores (c := 0) fin A (by simp [Coc]) m fun g h => by simp [e g h]
  simp only [Pi.zero_apply, sub_zero, smul_zero] at h
  refine ⟨_, fun g m => sub_eq_zero.1 (h g m).symm, fun W w => W.sum_mem fun q _ => w _ (a q), fun P z => ?_⟩
  rw [map_sum, Fintype.sum_eq_single o fun q n => z _ (a q) (mt (b q).1 n.symm), e _ ((b o).2 rfl)]

structure Summand (H N : Subgroup Γ) (ρ : Γ → Module.End k U) (χ : Γ → k) (π : U →ₗ[k] k) (v : U) : Prop where
  le : N ≤ H
  fin : N.relIndex H ≠ 0
  acts : Acts H ρ
  proj : ∀ g ∈ N, ∀ u, π (ρ g u) = χ g * π u
  incl : ∀ g ∈ N, ρ g v = χ g • v
  one : π v = 1
  off : ∀ g ∈ H, g ∉ N → π (ρ g v) = 0

variable (k H) in
structure Cond where
  sub : ∀ {U : Type} [AddCommGroup U] [Module k U], Subgroup Γ → (Γ → Module.End k U) → Submodule k (Γ → U)
  map : ∀ {U U' : Type} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U'] {N N' : Subgroup Γ}
    {ρ : Γ → Module.End k U} {ρ' : Γ → Module.End k U'} {c : Γ → U} {c' : Γ → U'} (F : U →ₗ[k] U'), c ∈ sub (U := U) N ρ →
    (∀ g ∈ (N' : Subgroup Γ), g ∈ N ∧ (∀ u, (ρ' g : Module.End k U') (F u) = F (ρ g u)) ∧ c' g = F (c g)) → c' ∈ sub N' ρ'
  cob : ∀ {U : Type} [AddCommGroup U] [Module k U] {N}, N ≤ H → ∀ (ρ : Γ → Module.End k U) u, (fun g => ρ g u - u) ∈ sub N ρ
  cor : ∀ {U : Type} [AddCommGroup U] [Module k U] {N : Subgroup Γ} {ρ : Γ → Module.End k U} {c},
    N.relIndex H ≠ 0 → Acts H ρ → Coc H ρ c → c ∈ sub N ρ → c ∈ sub H ρ

def Cond.triv [CharZero k] : Cond k H where
  sub N ρ := ⟨⟨⟨{c | ∃ u, ∀ g ∈ N, c g = ρ g u - u}, fun ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, fun g m => by simp [a g m, b g m]; abel⟩⟩, 0, by simp⟩,
    fun r _ ⟨u, a⟩ => ⟨r • u, fun g m => by simp [a g m, smul_sub]⟩⟩
  map F := fun ⟨u, a⟩ h => ⟨F u, fun g m => by simp [(h g m).2, a g (h g m).1]⟩
  cob _ _ u := ⟨u, fun _ _ => rfl⟩
  cor f A z := fun ⟨u, a⟩ => by
    obtain ⟨Q, _, r, o, -, -, h⟩ := cores f A z u a
    exact (Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := k)).2 (Fintype.card_pos_iff.2 ⟨o⟩).ne')).1 ⟨_, h⟩
end

def cj (l : G) (d : Γ →* G) : Γ →* G := (MulAut.conj l).toMonoidHom.comp d
theorem conjHom_apply₃ (l : G) (d : Γ →* G) (g) : cj l d g = l * d g * l⁻¹ := rfl

structure Ind (L K : Subgroup G) (ρ : G → Module.End k U) (ψ : G → k) (π : U →ₗ[k] k) (v : U) (t : ν → G) : Prop
    extends Summand L K ρ ψ π v where
  id : ∀ u, ρ 1 u = u
  mem : ∀ j, t j ∈ L
  inj : ∀ i j, t i * (t j)⁻¹ ∈ K → i = j
  ext : ∀ u u', (∀ j, π (ρ (t j) u) = π (ρ (t j) u')) → u = u'

namespace Ind
variable {L K : Subgroup G} {ρ : G → Module.End k U} {ψ : G → k} {π : U →ₗ[k] k} {v : U} {t : ν → G} (I : Ind L K ρ ψ π v t)
  {h : G → U} {l g : G}
include I

theorem summand (d : Γ →* G) (hl : l ∈ L) : Summand (L.comap d) (K.comap (cj l d)) (ρ ∘ d) (ψ ∘ cj l d) (π ∘ₗ ρ l) (ρ l⁻¹ v) := by
  have hi := L.inv_mem hl
  have le : ∀ g, cj l d g ∈ K → d g ∈ L := fun g m => (L.mul_mem_cancel_left hl).1 ((L.mul_mem_cancel_right hi).1 (I.le m))
  refine ⟨le, ?_, fun a x b y => by simpa using I.acts _ x _ y, fun g m u => ?_, fun g m => ?_, ?_, fun g m n => ?_⟩
  · rw [Subgroup.relIndex_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.map_le_iff_le_comap.2 fun g m => L.mul_mem (L.mul_mem hl m) hi)) I.fin
  all_goals simp only [Function.comp_apply, LinearMap.comp_apply]
  · rw [← I.proj _ m, ← I.acts _ (I.le m) _ hl, conjHom_apply₃, inv_mul_cancel_right, I.acts _ hl _ (le g m)]
  · rw [← map_smul, ← I.incl _ m, ← I.acts _ hi _ (I.le m), conjHom_apply₃, mul_assoc, inv_mul_cancel_left, I.acts _ (le g m) _ hi]
  · rw [← I.acts _ hl _ hi, mul_inv_cancel, I.id, I.one]
  · rw [← I.acts _ hl _ m, ← I.acts _ (L.mul_mem hl m) _ hi]; exact I.off _ (L.mul_mem (L.mul_mem hl m) hi) n

theorem coord (a : ν → k) (i) : π (ρ (t i) (∑ j, a j • ρ (t j)⁻¹ v)) = a i := by
  simp only [map_sum, map_smul, ← I.acts _ (I.mem _) _ (inv_mem (I.mem _))]
  rw [Fintype.sum_eq_single i fun j n => by rw [I.off _ (mul_mem (I.mem i) (inv_mem (I.mem j))) (mt (I.inj i j) n.symm), smul_zero]]
  simp [I.id, I.one]

theorem sum (u : U) : ∑ j, π (ρ (t j) u) • ρ (t j)⁻¹ v = u := I.ext _ _ (I.coord _)

theorem cover (hg : g ∈ L) : ∃ j, ∃ x ∈ K, x * t j = g := by
  by_contra! n
  have : ρ g⁻¹ v = 0 := I.ext _ _ fun j => by
    rw [← I.acts _ (I.mem j) _ (inv_mem hg), I.off _ (mul_mem (I.mem j) (inv_mem hg)) fun m => n j _ (inv_mem m) (by group)]; simp
  simpa [this] using (I.summand (.id G) hg).one

theorem conj (z : Coc L ρ h) (hl : l ∈ L) (m : l * g * l⁻¹ ∈ K) :
    π (ρ l (h g)) = π (h (l * g * l⁻¹)) + (ψ (l * g * l⁻¹) * π (h l) - π (h l)) := by
  have := congrArg π (z _ (I.le m) _ hl)
  rw [inv_mul_cancel_right, z l hl g ((I.summand (.id G) hl).le m), map_add, map_add, I.proj _ m] at this
  linear_combination this

theorem exists_cocycle_shapiro_eq {c : G → k} (z : ∀ a ∈ K, ∀ b ∈ K, c (a * b) = c a + ψ a * c b) : ∃ h, Coc L ρ h ∧ ∀ g ∈ K, π (h g) = c g := by
  have := (I.cover L.one_mem).nonempty
  choose! j r m e using fun g => I.cover (g := g)
  have mul : ∀ x ∈ K, ∀ g ∈ L, c (r (x * g)) = c x + ψ x * c (r g) := fun x hx g hg => by
    have xg := L.mul_mem (I.le hx) hg
    have e := fun g h => eq_mul_inv_of_mul_eq (e g h)
    have : j (x * g) = j g := I.inj _ _ (by simpa [e _ xg, e _ hg, mul_assoc] using K.mul_mem (inv_mem (m _ xg)) (K.mul_mem hx (m g hg)))
    rw [← z x hx _ (m g hg), e _ xg, e _ hg, this, mul_assoc]
  have : ∀ g ∈ L, ∃ u, ∀ x ∈ L, π (ρ x u) = c (r (x * g)) - c (r x) := fun g hg =>
    ⟨∑ j, (c (r (t j * g)) - c (r (t j))) • ρ (t j)⁻¹ v, fun y hy => by
      obtain ⟨j, x, hx, rfl⟩ := I.cover hy
      rw [I.acts _ (I.le hx) _ (I.mem j), I.proj x hx, I.coord, mul_assoc, mul x hx _ (I.mem j), mul x hx _ (mul_mem (I.mem j) hg)]; ring⟩
  choose! h hh using this
  have : Coc L ρ h := fun a x b y => I.ext _ _ fun j => by
    rw [map_add, map_add, ← I.acts _ (I.mem j) a x, hh _ (mul_mem x y) _ (I.mem j), hh a x _ (I.mem j), hh b y _ (mul_mem (I.mem j) x), mul_assoc]; ring
  refine ⟨fun g => h g - c (r 1) • (ρ g v - v), fun a x b y => by simp [this a x b y, I.acts a x b y]; module, fun g hg => ?_⟩
  have a := hh g (I.le hg) 1 L.one_mem; have b := mul g hg 1 L.one_mem
  simp only [I.id, one_mul, mul_one] at a b
  simp [a, b, I.proj g hg, I.one]; ring

theorem mackey (z : Coc L ρ h) (d : Γ →* G) (Φ : Cond k (L.comap d)) (χ : G → Module.End k k) (hχ : ∀ g a, χ g a = ψ g * a) :
    h ∘ d ∈ Φ.sub (L.comap d) (ρ ∘ d) ↔ ∀ l ∈ L, (fun g => π (h (cj l d g))) ∈ Φ.sub (K.comap (cj l d)) (χ ∘ cj l d) := by
  have cob := fun l hl => Φ.cob (I.summand (l := l) d hl).le (χ ∘ cj l d) (π (h l))
  refine ⟨fun m l hl => (Submodule.add_mem_iff_left _ (cob l hl)).1 (Φ.map (π ∘ₗ ρ l) m fun g hg =>
    ⟨(I.summand d hl).le hg, fun u => (hχ _ _).trans ((I.summand d hl).proj g hg u).symm, by simp [I.conj z hl hg, hχ, conjHom_apply₃]⟩), fun m => ?_⟩
  refine Φ.cor (Subgroup.relIndex_iInf_ne_zero fun j => (I.summand d (I.mem j)).fin) (I.summand d L.one_mem).acts
    (fun a x b y => by simpa using z _ x _ y) ?_
  rw [show h ∘ d = ∑ j, fun g => π (ρ (t j) (h (d g))) • ρ (t j)⁻¹ v by ext; simp [I.sum]]
  refine sum_mem fun j _ => Φ.map (LinearMap.toSpanSingleton k U (ρ (t j)⁻¹ v)) (add_mem (m _ (I.mem j)) (cob _ (I.mem j))) fun g hg => ?_
  have hg := Subgroup.mem_iInf.1 hg j
  refine ⟨hg, fun a => ?_, by simp only [I.conj z (I.mem j) hg, LinearMap.toSpanSingleton_apply]; simp [hχ, conjHom_apply₃]⟩
  simp only [LinearMap.toSpanSingleton_apply]
  rw [map_smul, (I.summand d (I.mem j)).incl g hg]; simp [hχ, smul_smul, mul_comm]

theorem triv [CharZero k] (z : Coc L ρ h) (D : Subgroup G) (H : ∀ l ∈ L, ∃ a, ∀ g ∈ K, l⁻¹ * g * l ∈ D → π (h g) = ψ g * a - a) :
    ∃ u, ∀ g ∈ L, g ∈ D → h g = ρ g u - u := by
  obtain ⟨u, e⟩ := (I.mackey z D.subtype .triv (fun g => .mulLeft k (ψ g)) fun _ _ => rfl).2 fun l hl =>
    (H l hl).imp fun a e g m => e _ m (by simp [conjHom_apply₃, mul_assoc])
  exact ⟨u, fun g a b => e ⟨g, b⟩ a⟩

theorem exists_fixed (D : Subgroup G) (hl : l ∈ L) (H : ∀ g ∈ K, l⁻¹ * g * l ∈ D → ψ g = 1) :
    ∃ u ≠ 0, (∀ g ∈ L, g ∈ D → ρ g u = u) ∧ ∀ x ∈ L, (∀ g ∈ D, x * g * l⁻¹ ∉ K) → π (ρ x u) = 0 := by
  have S := I.summand D.subtype hl
  obtain ⟨u, a, b, c⟩ := trace (M := k) S.fin S.acts (ρ l⁻¹ v) fun g m => by
    rw [S.incl g m, Function.comp_apply, H _ m (by simp [conjHom_apply₃, mul_assoc]), one_smul]
  refine ⟨u, fun e => by simpa [e] using (c _ S.off).trans S.one, fun g x y => a ⟨g, y⟩ x, fun x hx n => b (LinearMap.ker (π ∘ₗ ρ x)) fun g m => ?_⟩
  have xg : x * g ∈ L := L.mul_mem hx m
  have := I.off _ (L.mul_mem xg (inv_mem hl)) (n g g.2)
  rwa [I.acts _ xg _ (inv_mem hl), I.acts x hx g m] at this

theorem line {φ : G} (hφ : φ ∈ L) (ℓ : U →ₗ[k] k) (inv : ∀ u, ℓ (ρ φ u) = ℓ u) {u₀ : U} (n : ℓ u₀ ≠ 0) (sur : ∀ u, ∃ y, ρ φ y - y + ℓ u • u₀ = u) :
    ∃ l ∈ L, ∃ a ≠ 0, ∀ e ≠ 0, (∀ j : ℕ, l * φ ^ j * l⁻¹ ∈ K ↔ e ∣ j) → ψ (l * φ ^ e * l⁻¹) = 1 ∧ (∀ u, ρ φ u = u → ℓ u = a * e * π (ρ l u)) ∧
      ∀ h, Coc L ρ h → ℓ (h φ) = a * π (ρ l (h (φ ^ e))) := by
  obtain ⟨l, hl, a0⟩ : ∃ l ∈ L, ℓ (ρ l⁻¹ v) ≠ 0 := by
    by_contra! z; rw [← I.sum u₀] at n; simp [z _ (I.mem _)] at n
  refine ⟨l, hl, _, a0, fun e e0 he => ?_⟩
  have S : Summand L _ ρ (fun g => ψ (l * g * l⁻¹)) _ _ := I.summand (.id G) hl
  have me := (he e).2 dvd_rfl
  have succ : ∀ (j : ℕ) u, ρ (φ ^ (j + 1)) u = ρ (φ ^ j) (ρ φ u) := fun j => pow_succ φ j ▸ I.acts _ (pow_mem hφ j) _ hφ
  have inv : ∀ (j : ℕ) u, ℓ (ρ (φ ^ j) u) = ℓ u := Nat.rec (by simp [I.id]) fun j ih u => by rw [succ, ih, inv]
  have one : ψ (l * φ ^ e * l⁻¹) = 1 := by simpa [S.incl (φ ^ e) me, a0] using inv e (ρ l⁻¹ v)
  obtain ⟨m, hm⟩ : ∃ m : U →ₗ[k] k, ∀ u, m u = ∑ j ∈ .range e, (π ∘ₗ ρ l) (ρ (φ ^ j) u) := ⟨∑ j ∈ .range e, π ∘ₗ ρ l ∘ₗ ρ (φ ^ j), by simp⟩
  have key : ∀ u, m u = ℓ u * m u₀ := fun u => (sur u).elim fun y h => by
    have := Finset.sum_range_sub (fun j => (π ∘ₗ ρ l) (ρ (φ ^ j) y)) e
    simp only [Finset.sum_sub_distrib, succ, ← hm, S.proj (φ ^ e) me, one, pow_zero, I.id, one_mul, sub_self] at this
    simpa [this] using congrArg m h.symm
  have m1 : m (ρ l⁻¹ v) = 1 := by
    rw [hm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 e0.bot_lt) fun j m n => S.off _ (pow_mem hφ j) fun k =>
      n (Nat.eq_zero_of_dvd_of_lt ((he j).1 k) (Finset.mem_range.1 m)), pow_zero, I.id, S.one]
  have key : ∀ u, ℓ u = ℓ (ρ l⁻¹ v) * m u := fun u => by rw [key u, mul_left_comm, ← key, m1, mul_one]
  refine ⟨one, fun u f => ?_, fun h z => ?_⟩
  · have : ∀ j : ℕ, ρ (φ ^ j) u = u := Nat.rec (by simp [I.id]) fun j ih => by rw [succ, f, ih]
    simp [key u, hm, this, mul_assoc]
  · have : ∀ e : ℕ, h (φ ^ e) = ∑ j ∈ .range e, ρ (φ ^ j) (h φ) := Nat.rec (by simpa [I.id] using z 1 L.one_mem 1 L.one_mem) fun j ih => by
      rw [Finset.sum_range_succ, ← ih, pow_succ, z _ (pow_mem hφ j) _ hφ]
    simp [key (h φ), hm, this]

end Ind
end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
