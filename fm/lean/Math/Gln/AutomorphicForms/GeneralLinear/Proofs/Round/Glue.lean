import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part05

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Rq GaussianFoundations.Artin

namespace Glue
variable {k : Type} [Field k] [NumberField k]

theorem mono {α : 𝓞 k} {S T : Finset (Pl k)} (h : S ⊆ T) : Gd α S → Gd α T :=
  fun ⟨n, H⟩ => ⟨n, fun ξ z p c => H ξ z p fun v m => c v (h m)⟩

theorem supp {a : 𝓞 k} (h : a ≠ 0) : ∃ S : Finset (Pl k), ∀ v, v ∈ S ↔ a ∈ v.asIdeal :=
  ⟨(Ideal.finite_factors (I := Ideal.span {a}) (by simpa using h)).toFinset, fun v => by simp [Ideal.dvd_span_singleton]⟩

theorem near (α : 𝓞 k) (v : Pl k) (h : α ∉ v.asIdeal) :
    ∃ β : 𝓞 k, β - α ∈ v.asIdeal ∧ ((Ideal.absNorm (Ideal.span {β}) : ℕ) : 𝓞 k) ∉ v.asIdeal := by
  have q0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
  obtain ⟨S, hS⟩ := supp (k := k) (Nat.cast_ne_zero.2 q0)
  obtain ⟨β, hβ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun w => w.asIdeal) (fun _ => 1) (fun w _ => w.prime)
    (fun w _ w' _ e f => e (HeightOneSpectrum.ext f)) fun w => if w.1 = v then α else 1
  have m := (hS v).2 (Ideal.absNorm_mem _)
  refine ⟨β, by simpa using hβ v m, fun c => ?_⟩
  have a : Away (Ideal.absNorm v.asIdeal) (Ideal.span {β}) := by
    rw [away_iff_isCoprime, Ideal.isCoprime_iff_sup_eq]
    by_contra t
    obtain ⟨P, mP, le⟩ := Ideal.exists_le_maximal _ t
    simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem] at le
    let w : Pl k := ⟨P, mP.isPrime, fun e => q0 (by simpa [e] using le.2)⟩
    have := hβ w ((hS w).2 le.2)
    rw [pow_one, P.sub_mem_iff_right le.1] at this
    split_ifs at this with e
    · exact h (e ▸ this)
    · exact mP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  exact Away.notMem (r := Ideal.absNorm (Ideal.span {β})) (Nat.Coprime.symm a) v.isPrime.ne_top c
end Glue
open Glue

theorem l_all (hi : L_inter) (hp : L_prod) (hs : L_split) (hr : L_ray) (hg : RoundDef1) (k : Type) [Field k] [NumberField k]
    (α : 𝓞 k) (S : Finset (Pl k)) (h : ∀ v ∉ S, 2 * α ∉ v.asIdeal) : Gd α S := by
  obtain rfl | a0 := eq_or_ne α 0
  · exact ⟨0, fun ξ _ _ _ => finprod_eq_one_of_forall_eq_one fun v => by rw [sg, if_pos ⟨0, by simp⟩, one_zpow]⟩
  have base (β : 𝓞 k) (b : β ≠ 0) : ∃ T : Finset (Pl k), Gd β T ∧
      ∀ v, v ∈ T ↔ 2 * ((Ideal.absNorm (Ideal.span {β}) : ℕ) : 𝓞 k) ∈ v.asIdeal := by
    obtain ⟨m, ψ, R, e⟩ := hr k β b
    obtain ⟨T, hT⟩ := supp (a := 2 * ((Ideal.absNorm (Ideal.span {β}) : ℕ) : 𝓞 k))
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by simpa using b)))
    refine ⟨T, hg k β _ ψ T R (fun v w => e v (w.dvd (dvd_pow_self _ m.succ_ne_zero))) fun v n c => n ((hT v).2 ?_), hT⟩
    push_cast at c
    exact v.isPrime.mem_of_pow_mem _ c
  have one (v : Pl k) (n : v ∉ S) : ∃ T : Finset (Pl k), v ∉ T ∧ Gd α T := by
    have P := v.isPrime
    obtain ⟨t, a⟩ := not_or.1 (mt P.mul_mem_iff_mem_or_mem.2 (h v n))
    obtain ⟨β, c, N⟩ := near α v a
    have b : β ∉ v.asIdeal := fun m => a ((v.asIdeal.sub_mem_iff_right m).1 c)
    have b0 : β ≠ 0 := fun e => b (e ▸ zero_mem _)
    obtain ⟨T, gT, hT⟩ := base β b0
    obtain ⟨U, gU, hU⟩ := base (α * β) (mul_ne_zero a0 b0)
    have ab : α * β ∉ v.asIdeal := fun m => (P.mem_or_mem m).elim a b
    have g := hs k (α * β) α U v (fun m => (P.mem_or_mem m).elim t ab)
      (by convert v.asIdeal.mul_mem_left (-α) c using 1; ring) gU
    refine ⟨U.erase v ∪ T, by simpa [hT] using fun m => (P.mem_or_mem m).elim t N,
      hp k α β _ (fun w n m => n ?_) (mono Finset.subset_union_left g) (mono Finset.subset_union_right gT)⟩
    refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun e => ab (e ▸ m), (hU w).2 (w.asIdeal.mul_mem_left _ ?_)⟩)
    exact (Ideal.span_singleton_le_iff_mem _).2 m (Ideal.absNorm_mem _)
  obtain ⟨T, gT, -⟩ := base α a0
  suffices H : ∀ U : Finset (Pl k), Gd α (S ∪ U) → Gd α S from H T (mono Finset.subset_union_right gT)
  intro U
  induction U using Finset.induction with
  | empty => simp
  | insert v U _ ih =>
    intro g
    by_cases n : v ∈ S
    · exact ih (mono (by intro w; simp only [Finset.mem_union, Finset.mem_insert]; rintro (a | rfl | a) <;> simp [*]) g)
    · obtain ⟨T, m, gT⟩ := one v n
      refine ih (mono ?_ (hi k α _ _ g gT))
      intro w; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
      rintro ⟨a | rfl | a, b⟩ <;> simp_all

end GeneralLinearForms.Proofs₂.Round
