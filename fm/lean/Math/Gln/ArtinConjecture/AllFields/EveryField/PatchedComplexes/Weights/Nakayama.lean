import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open Module IsLocalRing
variable {L κ H H' H'' U A Λ : Type} [Field L] [AddCommGroup H] [Module L H] [AddCommGroup H'] [Module L H'] [AddCommGroup H''] [Module L H''] [CommRing U] [CommRing A] [CommRing Λ]

def OccursInSubquotient (T : κ → End L H) (t : κ → L) : Prop := ∃ P : Submodule L H, ∃ v ∉ P, ∀ a, (∀ w ∈ P, T a w ∈ P) ∧ T a v - t a • v ∈ P

variable {T : κ → End L H} {T' : κ → End L H'} {T'' : κ → End L H''} {t : κ → L}

theorem occ_of_finrank_iInf_maxGenEigenspace_ne_zero (c : ∀ a b, Commute (T a) (T b)) (ne : finrank L (⨅ a, (T a).maxGenEigenspace (t a) :) ≠ 0) : OccursInSubquotient T t := by
  have ex (q : Submodule L H → Prop) (Q : Submodule L H) (_ : FiniteDimensional L Q) (h : q Q) : ∃ P ≤ Q, Minimal q P := by
    obtain ⟨P, m⟩ := exists_minimalFor_of_wellFoundedLT (fun P => P ≤ Q ∧ q P) (finrank L ·) ⟨Q, le_rfl, h⟩
    have := Submodule.finiteDimensional_of_le m.1.1
    exact ⟨P, m.1.1, m.1.2, fun P' h le => (Submodule.eq_of_le_of_finrank_le le (m.2 ⟨le.trans m.1.1, h⟩ (Submodule.finrank_mono le))).ge⟩
  obtain ⟨P, le, min⟩ := ex (fun P => P ≠ ⊥ ∧ ∀ a, ∀ v ∈ P, T a v ∈ P) _ (.of_finrank_pos (Nat.pos_of_ne_zero ne))
    ⟨fun e => ne (by rw [e, finrank_bot]), fun a v m => (Submodule.mem_iInf _).2 fun b => End.mapsTo_maxGenEigenspace_of_comm (c b a) _ ((Submodule.mem_iInf _).1 m b)⟩
  obtain ⟨v, m, ne⟩ := P.ne_bot_iff.1 min.1.1
  refine ⟨⊥, v, ne, fun a => ⟨by simp, sub_eq_zero.2 (End.mem_eigenspace_iff.1 (min.2 (y := P ⊓ (T a).eigenspace (t a))
    ⟨?_, fun b w h => ⟨min.1.2 b w h.1, End.mapsTo_genEigenspace_of_comm (c a b) _ _ h.2⟩⟩ inf_le_left m).2)⟩⟩
  obtain ⟨k, z⟩ := (End.mem_maxGenEigenspace ..).1 ((Submodule.mem_iInf _).1 (le m) a)
  induction k generalizing v with
  | zero => exact (ne z).elim
  | succ k ih =>
    by_cases e : T a v - t a • v = 0
    · exact (Submodule.ne_bot_iff _).2 ⟨v, ⟨m, End.mem_eigenspace_iff.2 (sub_eq_zero.1 e)⟩, ne⟩
    · exact ih _ (sub_mem (min.1.2 a v m) (P.smul_mem _ m)) e (by rwa [pow_succ] at z)

theorem OccursInSubquotient.exact (o : OccursInSubquotient T' t) {α : H →ₗ[L] H'} {β : H' →ₗ[L] H''} (ex : LinearMap.ker β ≤ LinearMap.range α) (ca : ∀ a v, α (T a v) = T' a (α v))
    (cb : ∀ a v, β (T' a v) = T'' a (β v)) : OccursInSubquotient T t ∨ OccursInSubquotient T'' t := by
  obtain ⟨P, v, n, h⟩ := o
  by_cases m : β v ∈ P.map β
  · obtain ⟨w, m, e⟩ := m
    obtain ⟨u, q⟩ := ex (LinearMap.sub_mem_ker_iff.2 e.symm)
    refine .inl ⟨P.comap α, u, by simpa [q, P.sub_mem_iff_left m], fun a => ⟨fun w m => by simpa [ca] using (h a).1 _ m, ?_⟩⟩
    simpa [ca, q, smul_sub, sub_sub_sub_comm] using sub_mem (h a).2 (sub_mem ((h a).1 w m) (P.smul_mem (t a) m))
  · exact .inr ⟨_, _, m, fun a => ⟨by rintro _ ⟨w, m, rfl⟩; exact ⟨_, (h a).1 w m, cb a w⟩, _, (h a).2, by simp [cb]⟩⟩

theorem OccursInSubquotient.of_surjective (o : OccursInSubquotient T' t) {α : H →ₗ[L] H'} (s : Function.Surjective α) (c : ∀ a v, α (T a v) = T' a (α v)) : OccursInSubquotient T t := by
  obtain ⟨P, v, n, h⟩ := o
  obtain ⟨v, rfl⟩ := s v
  exact ⟨P.comap α, v, n, fun a => ⟨fun w m => by simpa [c] using (h a).1 _ m, by simpa [c] using (h a).2⟩⟩

theorem OccursInSubquotient.fg {E M : Type} [Ring E] [Module U E] [AddCommGroup M] [Module U M] [IsNoetherian U M] [Algebra U Λ] {g : Λ →+* L} (inj : Function.Injective g)
    (ρ : E →+* End L H) (sm : ∀ (u : U) W, ρ (u • W) = g (algebraMap U Λ u) • ρ W) (σ : E →ₗ[U] M) (z : ∀ W, σ W = 0 → ρ W = 0) {T : κ → E} {t : κ → Λ}
    (o : OccursInSubquotient (fun a => ρ (T a)) fun a => g (t a)) : (Algebra.adjoin U (.range t)).toSubmodule.FG := by
  obtain ⟨P, v, n, h⟩ := o
  let G : Submodule U (E × Λ) :=
    { carrier := {x | (∀ w ∈ P, ρ x.1 w ∈ P) ∧ ρ x.1 v - g x.2 • v ∈ P}
      zero_mem' := by simp
      add_mem' := fun a b => ⟨fun w m => by simpa using add_mem (a.1 w m) (b.1 w m), by simpa [add_smul, add_sub_add_comm] using add_mem a.2 b.2⟩
      smul_mem' := fun u x a => ⟨fun w m => by simpa [sm] using P.smul_mem (g (algebraMap U Λ u)) (a.1 w m),
        by simpa [sm, Algebra.smul_def u x.2, mul_smul, smul_sub] using P.smul_mem (g (algebraMap U Λ u)) a.2⟩ }
  let G' := G.map (σ.prodMap .id)
  have : IsNoetherian U G' := isNoetherian_of_injective (LinearMap.fst U M Λ ∘ₗ G'.subtype) <| (injective_iff_map_eq_zero _).2 <| by
    rintro ⟨_, x, m, rfl⟩ (e : σ x.1 = 0)
    exact Subtype.ext (Prod.ext e ((map_eq_zero_iff g inj).1 (not_not.1 fun ne : g x.2 ≠ 0 => n (by simpa [z _ e, P.smul_mem_iff ne] using m.2))))
  refine Submodule.FG.of_le_of_isNoetherian (T := LinearMap.range (LinearMap.snd U M Λ ∘ₗ G'.subtype)) fun c (m : c ∈ Algebra.adjoin U _) => ?_
  suffices ∃ W, (W, c) ∈ G from this.elim fun W m => ⟨⟨_, _, m, rfl⟩, rfl⟩
  induction m using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨T a, h a⟩
  | algebraMap u => rw [Algebra.algebraMap_eq_smul_one]; exact ⟨_, G.smul_mem u (x := (1, 1)) ⟨by simp, by simp⟩⟩
  | add _ _ _ _ a b => exact ⟨_, G.add_mem a.choose_spec b.choose_spec⟩
  | mul x y _ _ a b =>
    obtain ⟨⟨W, a⟩, W', b⟩ := And.intro a b
    exact ⟨W * W', fun w m => by simpa using a.1 _ (b.1 w m), by simpa [smul_sub, smul_smul, mul_comm] using add_mem (a.1 _ b.2) (P.smul_mem (g y) a.2)⟩

theorem eq_one_of_order (p : ℕ) [Fact p.Prime] [IsLocalRing A] [IsDomain A] [CharP A p] {u : A} (h : IsOfFinOrder u) (sm : ¬ IsUnit (u - 1)) : u = 1 := by
  obtain ⟨n, pos, e⟩ := h.exists_pow_eq_one
  obtain ⟨k, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p (Nat.Prime.ne_one Fact.out)
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← sub_eq_zero, ← geom_sum_mul, mul_eq_zero, sub_eq_zero] at e
  have r : residue A u = 1 := Ideal.Quotient.eq.2 sm
  exact e.resolve_left fun z => (((CharP.isUnit_natCast_iff (R := A) (p := p) Fact.out).2 nd).map (residue A)).ne_zero (by simpa [r] using congrArg (residue A) z)

theorem precomplete {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] (I : Ideal A) [IsPrecomplete I A] : IsPrecomplete I M := by
  refine AdicCompletion.of_surjective_iff.1 ((AdicCompletion.ofTensorProduct_surjective_of_finite I M).forall.2 fun x => LinearMap.mem_range.1 ?_)
  induction x with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | tmul a x =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I A a
    exact ⟨a • x, by rw [AdicCompletion.ofTensorProduct_tmul]; rfl⟩

theorem finite_adjoin [IsLocalRing U] [IsNoetherianRing U] [Finite (ResidueField U)] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra U Λ] [Algebra A Λ] [IsLocalHom (algebraMap A Λ)] {B : Subalgebra U Λ} (fg : B.toSubmodule.FG)
    (h : ∀ 𝔮 : Ideal U, 𝔮.IsPrime → (∀ u, ∀ a ∈ maximalIdeal A, algebraMap A Λ a = algebraMap U Λ u → u ∈ 𝔮) → maximalIdeal U ≤ 𝔮) {V : Set Λ} (le : V ⊆ B) :
    Module.Finite A (Algebra.adjoin A V) := by
  let M := Submodule.span A (B : Set Λ)
  let J : Ideal U :=
    { carrier := {u | ∀ b ∈ B, u • b ∈ maximalIdeal A • M}
      zero_mem' := by simp
      add_mem' := fun x y b m => by rw [add_smul]; exact add_mem (x b m) (y b m)
      smul_mem' := fun c u x b m => by rw [smul_assoc, smul_comm]; exact x _ (B.smul_mem m c) }
  have : Finite (U ⧸ J) := finite_quotient_iff.2 <| Ideal.exists_pow_le_of_le_radical_of_fg (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun 𝔮 q => h 𝔮 q.2 fun u a m e => q.1 fun b hb => ?_
    rw [Algebra.smul_def u, ← e, ← Algebra.smul_def a]
    exact Submodule.smul_mem_smul m (Submodule.subset_span hb)) (IsNoetherian.noetherian _)
  have := Submodule.finite_quotient_smul J (N := ⊤) ((Submodule.fg_top _).2 fg)
  obtain ⟨ι, _, c, hc⟩ : ∃ (ι : Type) (_ : Finite ι) (c : ι → M), ∀ b ∈ B, ∃ i, (c i).1 - b ∈ maximalIdeal A • M := by
    refine ⟨_, this, fun q => ⟨q.out.1, Submodule.subset_span q.out.2⟩, fun b m => ⟨Submodule.Quotient.mk ⟨b, m⟩, ?_⟩⟩
    have k (x : B.toSubmodule) (m : x ∈ J • (⊤ : Submodule U _)) : x.1 ∈ maximalIdeal A • M := Submodule.smul_induction_on m (fun u h b _ => h b b.2) fun _ _ => add_mem
    exact k _ ((Submodule.Quotient.eq _).1 (Submodule.Quotient.mk_out (Submodule.Quotient.mk ⟨b, m⟩)))
  have : IsHausdorff (maximalIdeal A) M := ⟨fun x h => Subtype.ext <| (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (map_maximalIdeal_lt_top (algebraMap A Λ)).ne).le <|
    Ideal.mem_iInf.2 fun n => by
      rw [← Ideal.map_pow]
      have := Submodule.smul_top_le_comap_smul_top (maximalIdeal A ^ n) M.subtype (SModEq.zero.1 (h n))
      rwa [Ideal.smul_top_eq_map] at this⟩
  have : IsPrecomplete (maximalIdeal A) (ι →₀ A) := precomplete _
  have : Module.Finite A M := .of_surjective (Finsupp.linearCombination A c) <| surjective_of_mkQ_comp_surjective (I := maximalIdeal A) <| by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Submodule.range_mkQ, LinearMap.range_eq_map, Submodule.map_le_iff_le_comap]
    refine Submodule.span_span_coe_preimage.ge.trans (Submodule.span_le.2 fun b m => ?_)
    obtain ⟨i, e⟩ := hc b m
    exact ⟨.single i 1, (Submodule.Quotient.eq _).2 (by simpa [Submodule.mem_smul_top_iff] using e)⟩
  exact .of_fg (N := (Algebra.adjoin A V).toSubmodule) <| .of_le_of_isNoetherian (T := M) <| by
    rw [Algebra.adjoin_eq_span]; exact Submodule.span_mono (Submonoid.closure_le (S := B.toSubmonoid) |>.2 le)
end ArtinAllFields.EF.Sh.WeightEigenvalues
