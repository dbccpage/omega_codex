import Gln.ArtinConjecture.AllFields.Chains.SplitFibrationTensor
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Cx.AffineBundleTrace
open Ch Sys Split Lc
open Kron (IsTest IsDist)

section
variable {p g : ℕ} [Fact p.Prime] {R W W' Q : Type} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [AddCommGroup Q]
  {Λ Λ' : AddSubgroup Q} {f : Q → W}

variable (R W Λ) in
def meanZero : Submodule R (Q → W) where
  carrier := {f | ∃ (ι : Type) (_ : Fintype ι) (l : ι → Q), IsUnit (Fintype.card ι : R) ∧ (∀ i, l i ∈ Λ) ∧ ∀ w, ∑ i, f (w + l i) = 0}
  zero_mem' := ⟨Unit, inferInstance, 0, by simp⟩
  add_mem' := by
    rintro f f' ⟨ι, _, l, u, m, z⟩ ⟨ι', _, l', u', m', z'⟩
    refine ⟨ι × ι', inferInstance, fun i => l i.1 + l' i.2, by simp [u, u'], fun i => add_mem (m _) (m' _), fun w => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, ← add_assoc]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    simp only [z']
    simp [add_right_comm w (l _), z]
  smul_mem' := by
    rintro r f ⟨ι, _, l, u, m, z⟩
    exact ⟨ι, _, l, u, m, fun w => by simp [← Finset.smul_sum, z]⟩

theorem meanZero_eq (h : f ∈ meanZero R W Λ) (inv : ∀ w, ∀ l ∈ Λ, f (w + l) = f w) (w) : f w = 0 := by
  obtain ⟨ι, _, l, u, m, z⟩ := h
  exact u.smul_eq_zero.1 (by simpa [inv _ _ (m _), Nat.cast_smul_eq_nsmul] using z w)

theorem meanZero_map (h : f ∈ meanZero R W Λ) (φ : W →+ W') (α : Q → Q) (hα : ∀ l ∈ Λ, ∃ l' ∈ Λ', ∀ w, α (w + l') = α w + l) :
    (fun w => φ (f (α w))) ∈ meanZero R W' Λ' := by
  obtain ⟨ι, _, l, u, m, z⟩ := h
  choose l' m' e using fun i => hα _ (m i)
  exact ⟨ι, _, l', u, m', fun w => by simp only [e, ← map_sum, z, map_zero]⟩

variable [TopologicalSpace Q]

theorem meanZero_integ [IsTopologicalAddGroup Q] (h : f ∈ meanZero R W Λ) (s : IsSch .univ f) {μ : Set Q → R} (D : IsDist .univ μ)
    (inv : ∀ l ∈ Λ, ∀ U, IsTest .univ U → μ ((l + ·) '' U) = μ U) : integ μ f = 0 := by
  obtain ⟨ι, _, l, u, m, z⟩ := h
  have s' (i) : IsSch .univ fun w => f (l i + w) := s.precomp (Homeomorph.addLeft (l i)).isClosedEmbedding
  have e (i) : (integ μ fun w => f (l i + w)) = integ μ f :=
    (integ_congr (s' i) fun U t _ => (inv _ (m i) U t).symm).trans (integ_image (add_left_surjective (l i)) μ f)
  have := integ_sum D (s := .univ) fun i _ => s' i
  simp only [e] at this
  simp only [add_comm (l _), z, integ_zero D.empty] at this
  exact u.smul_eq_zero.1 (by simpa [Nat.cast_smul_eq_nsmul] using this.symm)

open scoped Pointwise in
theorem exists_period [NonarchimedeanAddGroup Q] (s : IsSch .univ f) : ∃ V : OpenAddSubgroup Q, ∀ w, ∀ l ∈ V, f (w + l) = f w := by
  refine s.induction (P := fun f => ∃ V : OpenAddSubgroup Q, ∀ w, ∀ l ∈ V, f (w + l) = f w) ⟨⊤, by simp⟩ ?_ fun U x t => ?_
  · rintro f f' ⟨V, a⟩ ⟨V', b⟩
    exact ⟨V ⊓ V', fun w l m => by simp [a w l m.1, b w l m.2]⟩
  · obtain ⟨N, hN, le⟩ := compact_open_separated_add_right t.compact t.isOpen le_rfl
    obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean N hN
    exact ⟨V, fun w l m => if_congr ⟨fun h => by simpa using le (Set.add_mem_add h (hV (neg_mem m))), fun h => le (Set.add_mem_add h (hV m))⟩ rfl rfl⟩

theorem exists_mean {e : Q →+ Fin g → ℚ_[p]} (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (tame : Λ ≤ e.ker) {C : Set Q} (hC : IsCompact C)
    (le : (Λ : Set Q) ⊆ C) (s : IsSch .univ f) {M : Submodule R W} (mem : ∀ w, f w ∈ M) :
    ∃ f', IsSch .univ f' ∧ (∀ w, f' w ∈ M) ∧ (∀ w, ∀ l ∈ Λ, f' (w + l) = f' w) ∧ f - f' ∈ meanZero R W Λ := by
  have := ad.group
  obtain ⟨V, hV⟩ := exists_period s
  have := QuotientAddGroup.discreteTopology (N := V.1) V.isOpen
  let G := Λ.map (QuotientAddGroup.mk' V.1)
  have : Fintype G := ((hC.image (QuotientAddGroup.continuous_mk (N := V.1))).finite_of_discrete.subset (Set.image_mono le)).fintype
  choose l m hl using fun x : G => AddSubgroup.mem_map.1 x.2
  have u : IsUnit (Fintype.card G : R) := by
    refine .natCast_of_isNilpotent_of_coprime nil ((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun dv => ?_)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p dv
    obtain ⟨n, nd, hn⟩ := ad.tame V (l x) (tame (m x))
    refine nd (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext ?_))
    rw [AddSubgroup.coe_nsmul, ← hl, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 hn
  have inv (w x) (hx : x ∈ Λ) : ∑ i, f (w + x + l i) = ∑ i, f (w + l i) := by
    obtain ⟨y, hy⟩ : ∃ y : G, y.1 = QuotientAddGroup.mk' V.1 x := ⟨⟨_, x, hx, rfl⟩, rfl⟩
    refine Fintype.sum_equiv (.addLeft y) _ _ fun i => ?_
    obtain ⟨z, hz, e⟩ := (QuotientAddGroup.mk'_eq_mk' V.1 (x := x + l i) (y := l (y + i))).1 (by rw [map_add, hl, hl, ← hy]; rfl)
    rw [← hV _ z hz]; simp only [Equiv.coe_addLeft, ← e, add_assoc]
  refine ⟨fun w => (↑u.unit⁻¹ : R) • ∑ i, f (w + l i), (IsSch.sum (O := .univ) (f := fun i w => f (w + l i)) fun i _ =>
    s.precomp (Homeomorph.addRight (l i)).isClosedEmbedding).const_smul _,
    fun w => M.smul_mem _ (sum_mem fun _ _ => mem _), fun w x hx => by simp only [inv w x hx], G, _, l, u, m, fun w => ?_⟩
  simp only [Pi.sub_apply, inv _ _ (m _), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, u.mul_val_inv, one_smul, sub_self]

variable {Y : Type} (L : Y → AddSubgroup Q)
variable (R W) in
def meanZeros : Submodule R (Y × Q → W) := ⨅ y, (meanZero R W (L y)).comap (LinearMap.funLeft R W (y, ·))

omit [TopologicalSpace Q] in
theorem mem_meanZeros {k : Y × Q → W} : k ∈ meanZeros R W L ↔ ∀ y, (fun w => k (y, w)) ∈ meanZero R W (L y) := Submodule.mem_iInf _

theorem exists_means {e : Q →+ Fin g → ℚ_[p]} (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (tame : ∀ y, L y ≤ e.ker)
    (bdd : ∀ y, ∃ C, IsCompact C ∧ (L y : Set Q) ⊆ C) {𝒮 : Submodule R (Y → W)}
    (cut : 𝒮 ≤ .span R {f | f ∈ 𝒮 ∧ ∀ y y', f y ≠ 0 → f y' ≠ 0 → L y = L y'}) {k} (m : k ∈ schwartzTensor Q 𝒮) :
    ∃ k' ∈ schwartzTensor Q 𝒮, (∀ y w, ∀ l ∈ L y, k' (y, w + l) = k' (y, w)) ∧ k - k' ∈ meanZeros R W L := by
  have := ad.t2
  let G : Submodule R (Y × Q → W) :=
    { carrier := {k | ∃ k' ∈ schwartzTensor Q 𝒮, (∀ y w, ∀ l ∈ L y, k' (y, w + l) = k' (y, w)) ∧ k - k' ∈ meanZeros R W L}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨k, a, b, c⟩ ⟨k', a', b', c'⟩ => ⟨k + k', add_mem a a', by simp +contextual [b, b'], by rw [add_sub_add_comm]; exact add_mem c c'⟩
      smul_mem' := fun r _ ⟨k, a, b, c⟩ => ⟨r • k, Submodule.smul_mem _ r a, by simp +contextual [b], by rw [← smul_sub]; exact Submodule.smul_mem _ r c⟩ }
  refine Submodule.span_le (p := G).2 ?_ m
  rintro _ ⟨f, hf, U, hU, rfl⟩
  let F : (Y → W) →ₗ[R] Y × Q → W := .pi fun z => (if z.2 ∈ U then 1 else 0 : R) • .proj z.1
  have hF (f z) : F f z = (if z.2 ∈ U then 1 else 0 : R) • f z.1 := rfl
  refine Set.mem_of_eq_of_mem (y := F f) (by ext z; simp [hF]) (Submodule.span_le (p := G.comap F).2 ?_ (cut hf))
  rintro f ⟨hf, const⟩
  obtain rfl | ne := eq_or_ne f 0
  · exact zero_mem _
  obtain ⟨y₀, h₀⟩ := ne_iff.1 ne
  obtain ⟨C, hC, le⟩ := bdd y₀
  obtain ⟨u, s, -, inv, z⟩ := exists_mean ad nil (tame y₀) hC le (IsSch.ite hU (1 : R)) (M := ⊤) fun _ => trivial
  refine ⟨fun z => u z.2 • f z.1, mem_schwartzTensor.2 ⟨s.comp (· • f) (zero_smul _ _), fun w => 𝒮.smul_mem (u w) hf⟩, fun y w l m => ?_,
    (mem_meanZeros L).2 fun y => ?_⟩ <;> by_cases hy : f y = 0
  · simp [hy]
  · simp only [inv w l (const y y₀ hy h₀ ▸ m)]
  · simp only [Pi.sub_apply, hF, hy, smul_zero, sub_self]; exact Submodule.zero_mem _
  · simp only [Pi.sub_apply, hF, ← sub_smul, const y y₀ hy h₀]
    exact meanZero_map z (LinearMap.toSpanSingleton R W (f y)).toAddMonoidHom id fun l m => ⟨l, m, fun _ => rfl⟩
end

variable {R Γ L I J A B C : Type} [CommRing R] [Group Γ] [Group L] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

structure IsSub (Θ : Sys R Γ I A) (T : Sys R Γ I C) (r : I → I) (𝒜 : Submodule R A) (ι : A →ₗ[R] C) : Prop where
  left : Θ.Valid
  right : T.Valid
  act : T.act = Θ.act
  vx : ∀ γ i, r (Θ.act γ i) = Θ.act γ (r i)
  sub : ∀ s : List I, Θ.sub (s.map r) = 𝒜
  out : ∀ s : List I, s.map r = s ∨ Θ.sub s = ⊥
  eqv : ∀ γ, ∀ a ∈ 𝒜, ι (Θ.ρ γ a) = T.ρ γ (ι a)
  mem : ∀ s, ∀ a ∈ 𝒜, ι a ∈ T.sub s
  null : ∀ s : List I, s ≠ [] → ∀ a ∈ 𝒜, a ∈ Θ.null (s.map r) ↔ ι a ∈ T.null s

namespace IsSub
variable {Θ : Sys R Γ I A} {T : Sys R Γ I C} {Ψ : Sys R L J B} {r : I → I} {𝒜 : Submodule R A} {ι : A →ₗ[R] C} (h : IsSub Θ T r 𝒜 ι)
  {q : Γ → L} {π : I → J} {g : ℕ} {c : List I → C → B} {c' : List I → A → B}
include h

theorem le {s a} (m : a ∈ Θ.sub s) : a ∈ 𝒜 :=
  (h.out s).elim (fun e => by rwa [← e, h.sub] at m) fun e => bot_le (a := 𝒜) (e.le m)

theorem cases {s a} (m : a ∈ Θ.sub s) : s.map r = s ∨ a = 0 := (h.out s).imp_right (·.le m)

theorem null' {s a} (ne : s ≠ []) (m : a ∈ Θ.sub s) (n : a ∈ Θ.null s) : ι a ∈ T.null s := by
  obtain e | rfl := h.cases m
  · exact (h.null s ne a (h.le m)).1 (by rwa [e])
  · simp

theorem isCocycle (k : T.IsCocycle Ψ q (π ∘ r) g c) (act : ∀ γ i, π (Θ.act γ i) = Ψ.act (q γ) (π i)) (hc : ∀ t, ∀ a ∈ 𝒜, c' t a = c t (ι a)) :
    Θ.IsCocycle Ψ q π g c' := by
  have hc {s a} (m : a ∈ Θ.sub s) (t) := hc t a (h.le m)
  have mem {s a} (m : a ∈ Θ.sub s) := h.mem s a (h.le m)
  have z (t) (l : t.length = g + 1) (P : Submodule R B) : c t (ι 0) ∈ P := by simp [(k.lin t l).zero]
  refine ⟨⟨act, fun t l => .of_comb fun x a m b n => ?_, fun γ t l a m => ?_, fun s t u l a m => ?_, fun s t u l a m n => ?_⟩, fun s t u l a m => ?_⟩ <;>
    simp only [hc m]
  · rw [hc n, hc (add_mem (Submodule.smul_mem _ x m) n), map_add, map_smul, (k.lin t l).comb x (mem m) (mem n)]
  · rw [hc (h.left.sub_act γ t a m), h.eqv γ a (h.le m), ← h.act, k.eqv γ t l _ (mem m)]
  all_goals obtain e | rfl := h.cases m
  · rw [← e, List.map_map]; exact k.sub s t u l _ (mem m)
  · exact z t l _
  · rw [← e, List.map_map]; exact k.null s t u l _ (mem m) (h.null' (by rintro rfl; simp [List.subset_nil.1 u] at l) m n)
  · exact z t l _
  · rw [← e, List.map_map]; exact k.closed s t u l _ (mem m)
  · exact ArtinSoluble.Z.K.cob_mem fun t' _ e => z t' (by omega) _

theorem isEquiv (v : Ψ.Valid) (k : T.IsCap Ψ q (π ∘ r) g c) (k' : Θ.IsCap Ψ q π g c') {e : ℤ} (eq : Ch.IsEquiv R e (T.cap Ψ (π ∘ r) g c))
    (N : Submodule R C) (st : ∀ γ, ∀ x ∈ N, T.ρ γ x ∈ N) (disj : ∀ a ∈ 𝒜, ι a ∈ N → ι a = 0)
    (dec : ∀ s, ∀ x ∈ T.sub s, ∃ a ∈ 𝒜, x - ι a ∈ N ∧ (x ∈ T.null s → ι a ∈ T.null s) ∧ ∀ t, c' (t.map r) a = c t x) :
    Ch.IsEquiv R e (Θ.cap Ψ π g c') := by
  have lin (s : List I) : LinOn 𝒜 (Θ.of (s.map r)) := h.sub s ▸ (isCo_of Θ).lin _
  obtain ⟨η, nil, key⟩ : ∃ η : List I → C → Θ.Ch, (∀ x, η [] x = 0) ∧ ∀ {x a}, a ∈ 𝒜 → x - ι a ∈ N → ∀ s, η s x = Θ.of (s.map r) a := by
    refine ⟨fun s x => Θ.of (s.map r) (Classical.epsilon fun a => a ∈ 𝒜 ∧ x - ι a ∈ N), fun _ => of_nil, fun {x a} m n s => ?_⟩
    obtain rfl | ne := eq_or_ne s []
    · simp
    obtain ⟨m', n'⟩ := Classical.epsilon_spec (p := fun a => a ∈ 𝒜 ∧ x - ι a ∈ N) ⟨a, m, n⟩
    have z := disj _ (sub_mem m' m) (by simpa using sub_mem n n')
    have := (lin s).add _ (sub_mem m' m) _ m
    rwa [of_null ((h.null s ne _ (sub_mem m' m)).2 (z ▸ zero_mem _)), sub_add_cancel, zero_add] at this
  have i : Θ.IsMap T id id ι := ⟨fun _ _ => by rw [h.act]; rfl, fun _ _ => ⟨by simp, by simp⟩, fun γ s _ a m => h.eqv γ a (h.le m),
    fun s _ a m => h.mem _ a (h.le m), fun s ne a m n => by simpa using h.null' ne m n⟩
  have m : T.IsCo η := by
    refine ⟨nil, fun s => .of_comb fun u x m y n => ?_, fun s x m n => ?_, fun γ s x m _ => ?_⟩ <;>
      obtain ⟨a, ha, na, nu, -⟩ := dec s x m <;> rw [key ha na]
    · obtain ⟨b, hb, nb, -⟩ := dec s y n
      rw [key hb nb, ← (lin s).comb u ha hb]
      exact key (add_mem (𝒜.smul_mem u ha) hb) (by rw [map_add, map_smul, add_sub_add_comm, ← smul_sub]; exact add_mem (N.smul_mem u na) nb) s
    · exact of_eq_zero ((em _).imp_right fun ne => .inr ((h.null s (by simpa using ne) a ha).2 (nu n)))
    · rw [key (h.le (h.left.sub_act γ _ a ((h.sub s).ge ha))) (by rw [h.eqv _ a ha, ← (h.right.lin γ).map_sub]; exact st γ _ na),
        ← h.left.of_act γ ((h.sub s).ge ha)]
      simp only [List.map_map, comp_def, h.act, h.vx]
  refine isEquiv_of_section (m.isHom h.right (fun s x hx => ?_) fun s _ x hx => ?_) (i.isHom h.left h.right) ?_ ?_
  · obtain ⟨a, ha, na, -⟩ := dec s x hx
    rw [key ha na]; exact of_mem (by simp)
  · obtain ⟨a, ha, na, -⟩ := dec s x hx
    simp only [key ha na, h.left.d_of ((h.sub s).ge ha), ArtinSoluble.Z.K.cob_map]
  · refine Ch.ind (fun s a ha => ?_) fun x y a b => by simp only [map_add, a, b]
    rw [i.map_of ha, m.desc_of (h.mem _ a (h.le ha)), key (h.le ha) (by simp)]
    obtain e | e := h.cases ha <;> simp [e]
  · suffices Θ.cap Ψ π g c' ∘ₗ T.desc η = T.cap Ψ (π ∘ r) g c by rwa [this]
    refine hom_ext fun s ne x hx => ?_
    obtain ⟨a, ha, na, -, hc⟩ := dec s x hx
    rw [LinearMap.comp_apply, m.desc_of hx, key ha na, k'.cap_of h.left v ((h.sub s).ge ha), k.cap_of h.right v hx, List.length_map,
      ← List.map_take, ← List.map_drop, hc, List.map_map]
end IsSub
end ArtinAllFields.Cx.AffineBundleTrace
