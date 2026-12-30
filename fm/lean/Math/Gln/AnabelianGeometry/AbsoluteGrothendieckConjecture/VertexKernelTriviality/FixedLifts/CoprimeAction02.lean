import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.CyclicGroupOperators

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
section
variable {F : Type} [Group F] {p : ℕ} [Fact p.Prime]

theorem autCommutator_sup_le_of_coprime_relIndex (N K1 K2 : Subgroup F) (φ : MulAut F) (a : ℕ) (hq : ∀ k ∈ K1, (φ ^ p ^ a) k * k⁻¹ ∈ N)
    (hy : ∀ u ∈ N, φ u ∈ N) (h1 : N ≤ K1) (h2 : N ≤ K2)
    (hK : K1 ≤ Subgroup.normalizer (N : Set F)) (hcm : ∀ k ∈ K1, k * (φ k)⁻¹ ∈ K1 ⊓ K2)
    (hc : Nat.Coprime p (N.relIndex K1)) : CmA K1 φ ⊔ N ≤ CmA K2 φ ⊔ N := by
  refine sup_le (autCommutator_le_of_forall_mem fun k hk => ?_) le_sup_right
  have hC : CmA K1 φ ⊔ N ≤ K1 ⊓ K2 := sup_le (autCommutator_le_of_forall_mem hcm) (le_inf h1 h2)
  let τ : F ⧸ N → F ⧸ N := Quotient.map' (fun g : F => φ g) (by
    intro g h hgh
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    have := hy _ hgh
    rwa [map_mul, map_inv] at this)
  have hτ : ∀ g : F, τ (g : F ⧸ N) = ((φ g : F) : F ⧸ N) := fun _ => rfl
  have hit : ∀ (i : ℕ) (g : F), τ^[i] (g : F ⧸ N) = (((φ ^ i) g : F) : F ⧸ N) := by
    intro i
    induction i with
    | zero => intro g; simp
    | succ i ih =>
      intro g
      rw [Function.iterate_succ_apply, hτ, ih, pow_succ, MulAut.mul_apply]
  have hfix : ∀ u ∈ N, ∀ g ∈ K1, ((u * g : F) : F ⧸ N) = (g : F ⧸ N) := by
    intro u hu g hg
    rw [QuotientGroup.eq]
    have := (Subgroup.mem_normalizer_iff''.1 (hK hg) _).1 (N.inv_mem hu)
    convert this using 1
    group
  obtain ⟨c, hcC, hf⟩ := exists_fixedPoint_in_orbit_of_iterate (p := p) N (CmA K1 φ ⊔ N) (fun (g : F) (s : F ⧸ N) => g • s) τ a (k : F ⧸ N)
    (fun s => one_smul F s) (fun g _ h _ s => mul_smul g h s) (fun u hu _ => hfix u hu k hk)
    (coprime_relIndex_of_le N _ K1 le_sup_right (hC.trans inf_le_left) hc)
    (fun m hm => ⟨(m * k * (φ (m * k))⁻¹)⁻¹ * m,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator (K1.mul_mem (hC hm).1 hk)))) hm, by
        change τ ((m * k : F) : F ⧸ N) = (((m * k * (φ (m * k))⁻¹)⁻¹ * m * k : F) : F ⧸ N)
        rw [hτ]
        congr 1
        group⟩)
    (fun m hm => by
      change τ^[p ^ a] ((m * k : F) : F ⧸ N) = ((m * k : F) : F ⧸ N)
      have h3 := K1.mul_mem (hC hm).1 hk
      have h4 := hfix _ (hq _ h3) _ h3
      rw [inv_mul_cancel_right] at h4
      rw [hit, h4])
  change τ ((c * k : F) : F ⧸ N) = ((c * k : F) : F ⧸ N) at hf
  rw [hτ, QuotientGroup.eq] at hf
  have hn := (Subgroup.mem_normalizer_iff.1 (hK hk) _).1 hf
  have hm : c⁻¹ * (φ c⁻¹)⁻¹ ∈ CmA K2 φ := mul_apply_inv_mem_autCommutator (K2.inv_mem (hC hcC).2)
  have he : k * (φ k)⁻¹ = k * ((φ (c * k))⁻¹ * (c * k)) * k⁻¹ * (c⁻¹ * (φ c⁻¹)⁻¹) := by
    rw [map_mul, map_inv]
    group
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hn) (Subgroup.mem_sup_left hm)
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S : Sys F 0} {a : Act S}
  {γ : a.E} {M A : OpenSubgroup F} {p l g j e : ℕ} [Fact p.Prime] [Fact l.Prime]

omit [IsTopologicalGroup F] in
theorem coprime_relIndex_of_prime_ne (hl : l ≠ p) (h : HasPrimePowerIndex l M A) : Nat.Coprime p ((M : Subgroup F).relIndex A) := by
  obtain ⟨b, hb⟩ := h
  rw [hb]
  exact ((Nat.coprime_primes Fact.out Fact.out).2 hl.symm).pow_right b

theorem dart_stabilizer_fixed_mod_vertexKernel (hl : l ≠ p) (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (cy : DartStabiliserCyclic S) (hA : Nle M A)
    (hp : HasPrimePowerIndex l M A) (kA : PreservesSubgroup (a.κ γ) A) (kM : PreservesSubgroup (a.κ γ) M) (hT : a.Tr A M (γ ^ p ^ j))
    (he : ¬ p ^ (e + 1) ∣ l - 1) (c : (S.X M).Dt) (hc : a.ed M γ c = c) :
    ∀ s ∈ A, (S.X M).ad s c = c → s * (a.κ (γ ^ p ^ e) s)⁻¹ ∈ (S.X M).K ((S.X M).tgt c) := by
  let R : Subgroup F :=
    { carrier := {s : F | s ∈ A ∧ (S.X M).ad s c = c}
      one_mem' := ⟨A.one_mem, (S.X M).ad_N 1 (Subgroup.one_mem _) c⟩
      mul_mem' := fun {s t : F} hs ht => ⟨A.mul_mem hs.1 ht.1, by
        rw [(S.X M).ad_mul s (hA.2 hs.1) t (hA.2 ht.1), ht.2, hs.2]⟩
      inv_mem' := fun {s : F} hs => ⟨A.inv_mem hs.1, by
        have h := (S.X M).ad_mul s⁻¹ (hA.2 (A.inv_mem hs.1)) s (hA.2 hs.1) c
        rw [inv_mul_cancel, (S.X M).ad_N 1 (Subgroup.one_mem _), hs.2] at h
        exact h.symm⟩ }
  obtain ⟨ν, hν, h1, h2⟩ := cy M A c hA
  obtain ⟨r, hr⟩ := hp
  have hK := hX.2.2.2.2.2.1 ((S.X M).tgt c)
  have hv : a.ev M γ ((S.X M).tgt c) = (S.X M).tgt c := by rw [(ok.gr M γ kM c).2, hc]
  have hR : ∀ s ∈ R, a.κ γ s ∈ R := fun s hs => ⟨(kA s).2 hs.1, by
    have := dartOperator_dartAction ok kM (hA.2 hs.1) c
    rw [hs.2, hc] at this
    exact this.symm⟩
  have key := pow_apply_mul_inv_mem_of_cyclic_mod (r := r) (j := j) Fact.out Fact.out hl he (a.κ γ) R ((S.X M).K ((S.X M).tgt c)) R ν
    (le_normaliser_of_conj_mem₂ fun s hs u hu => by
      have := hK.2.2.2 s (hA.2 hs.1) u hu
      rwa [(hX.2.1 s (hA.2 hs.1) c).2, hs.2] at this)
    hR (fun s hs _ => (preserves_vertexKernel_of_fixed ok kM hv s).2 hs) hR le_rfl ⟨hν, h1⟩ (fun s hs => h2 s hs.1 hs.2)
    (hK.1 (by rw [← hr]; exact pow_relIndex_mem_of_le_normaliser hA.2 hν))
    (fun s hs => hK.1 (by rw [← map_pow]; exact hT.2.2.2 s hs.1))
  intro s hs hs2
  have := Subgroup.inv_mem _ (key s ⟨hs, hs2⟩)
  rwa [mul_inv_rev, inv_inv, ← map_pow] at this

end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
