import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LetterStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.ThinSets
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Selection
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Unramified

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N

theorem join : Join := by
  rintro t hE ⟨n, l, d, Δ, D, hl, hd, hS, hT⟩ c₁ c₂ h₁ h₂
  have g0 : 0 < Int.gcd c₁ c₂ := Int.gcd_pos_of_ne_zero_left _ h₁
  obtain ⟨a₁, a₂, hc, e₁, e₂⟩ := Int.exists_gcd_one g0
  generalize Int.gcd c₁ c₂ = g at g0 e₁ e₂
  have k := hE n l d Δ D t a₁ a₂ hl hd hS (Int.isCoprime_iff_gcd_eq_one.2 hc) (h₂.imp (fun h z => h (by rw [e₂, z, zero_mul]))
    fun h => h.of hT fun p _ hp => (em (D.Tr p (t p))).elim (fun a => .inr ⟨a, hp⟩) .inl)
  refine ((k.union hT).union (thin_dvd (c := g) (by exact_mod_cast g0.ne'))).mono fun p hp h => ?_
  have : (p : ℤ) ∣ (a₁ * t p + a₂) * g := by
    have h' : (p : ℤ) ∣ c₁ * t p + c₂ := h
    rwa [e₁, e₂, show a₁ * g * t p + a₂ * g = (a₁ * t p + a₂) * g by ring] at h'
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this with a | a
  · exact .inl ((em (D.Tr p (t p))).imp (fun b => ⟨b, a⟩) id)
  · exact .inr a

theorem tie_of_choice_of_places : Tie := by
  refine fun hE => ⟨fun ⟨t, h, hT⟩ hO c => ?_, fun ⟨t, h, hT⟩ c hc => ?_⟩
  · have f : Fat {p | ¬ (p : ℤ) ∣ t p} := Fat.of hO hT fun p _ hp => by
      by_cases a : t p = tau p
      · exact .inr fun k => hp (a ▸ k)
      by_cases b : t p = -tau p
      · exact .inr fun k => hp (dvd_neg.1 (b ▸ k))
      exact .inl ⟨a, b⟩
    refine (((join t hE h 1 (-c) one_ne_zero (.inr f)).union (join t hE h (-1) (-c) (by norm_num) (.inr f))).union hT).mono
      fun p _ (hp : (p : ℤ) ∣ tau p - c) => ?_
    by_cases a : t p = tau p
    · exact .inl (.inl (show (p : ℤ) ∣ _ by rw [a]; convert hp using 1; ring))
    by_cases b : t p = -tau p
    · exact .inl (.inr (show (p : ℤ) ∣ _ by rw [b]; convert hp using 1; ring))
    exact .inr ⟨a, b⟩
  · have ne : 8 - c ≠ 0 := sub_ne_zero.2 hc.symm
    refine (((join t hE h 16 _ (by norm_num) (.inl ne)).union (join t hE h (-16) _ (by norm_num) (.inl ne))).union hT).mono
      fun p _ (hp : (p : ℤ) ∣ r12 p - c) => ?_
    by_cases a : (p : ℤ) ∣ r12 p - 8 - 16 * t p
    · exact .inl (.inl (show (p : ℤ) ∣ _ by convert dvd_sub hp a using 1; ring))
    by_cases b : (p : ℤ) ∣ r12 p - 8 + 16 * t p
    · exact .inl (.inr (show (p : ℤ) ∣ _ by convert dvd_sub hp b using 1; ring))
    exact .inr ⟨a, b⟩

theorem Plc.wt_nonneg {L : Type} [Field L] [NumberField L] (v : Plc L) : 0 ≤ v.wt :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
theorem Plc.inj {L : Type} [Field L] : Function.Injective (Plc.I (L := L))
  | ⟨p, I, a, b, _⟩, ⟨q, _, _, b', _⟩, rfl => by
    obtain rfl : p = q := Subtype.ext (prime_uniq a.ne_top p.2 q.2 b b')
    rfl

theorem cone_selection : ConeSelectionStatement := by
  intro b F H Q hH hQ h
  obtain ⟨S, hS, hc, hs⟩ := mem_countableGenerate_iff.1 h
  have : ∀ j, Nonempty (Plc (F.L j)) := fun j => let ⟨p, I, a, b, c, d⟩ := exists_unr (F.L j); ⟨⟨⟨p, a⟩, I, b, c, d⟩⟩
  obtain ⟨u, hu⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have k : ∀ i, ∃ f, Light b H f ∧ u i = {v : Win F | Tendsto (fun j => f j (v j)) b.U (𝓝 0)} := fun i => by
    rcases (hu ▸ Set.mem_range_self i : u i ∈ insert Set.univ S) with e | e
    · exact ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, 0, .of_forall fun _ _ => by simp⟩, e.trans (by ext; simp)⟩
    · exact hS e
  choose f hf e using k
  obtain ⟨v, a, c⟩ := pick b.U b.le (fun j => Plc (F.L j)) (fun _ v => v.wt) (fun _ v => v.wt_nonneg) H hH f (fun i => (hf i).1) (fun i => (hf i).2) Q hQ
  refine hs (a := v) (fun s m => ?_) c
  obtain ⟨i, rfl⟩ : s ∈ Set.range u := hu ▸ Set.mem_insert_of_mem _ m
  rw [e]; exact a i

end PeriodBoundConeSystems
