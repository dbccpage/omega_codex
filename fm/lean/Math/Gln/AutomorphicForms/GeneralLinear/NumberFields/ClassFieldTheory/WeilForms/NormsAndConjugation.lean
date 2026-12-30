import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical commutatorElement

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre
namespace NormsAndConjugation
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {F : Pre} {i : N →+* Qbar} {w u : F.W} {σ : Gal(N/K)}

theorem aut (O : F.Ok) (σ : Gal(N/K)) (hu : u ∈ F.H i) : inc (σ : N →+* N) (F.a (i.comp σ) u) = F.a i u := by
  choose y hy using exists_act O.basic.1 i
  have A := O.basic.2 _ i
  have e : (Finset.univ.filter fun j : N →+* Qbar => j.comp (σ : N →+* N) = i.comp σ) = {i} := by
    ext j
    simp [RingHom.cancel_right (f := (σ : N →+* N)) σ.surjective]
  have m : y i ∈ F.H i := mem_H_iff.2 (hy i)
  rw [O.transfer _ _ _ i y hy u (H_le _ hu), e, Finset.prod_singleton, mem_H_iff.1 hu, A.mul _ (mul_mem (inv_mem m) hu) _ m, A.mul _ (inv_mem m) _ hu, A.inv m, inv_mul_cancel_comm]

theorem conj_mem (h : F.Over i w σ) (hu : u ∈ F.H i) : w * u * w⁻¹ ∈ F.H i :=
  (over_one (K := K)).1 (by simpa using (h.mul (over_one.2 hu)).mul h.inv)

theorem conj (O : F.Ok) (h : F.Over i w σ) (hu : u ∈ F.H i) : F.a i (w * u * w⁻¹) = inc (σ : N →+* N) (F.a i u) := by
  rw [← aut O σ (conj_mem h hu), ← over_iff.1 h, (O.basic.2 _ i).conj w u hu]

theorem transfer [IsGalois K N] (O : F.Ok) (h : F.Over i w σ) (y : Gal(N/K) → F.W) (hy : ∀ τ, F.Over i (y τ) τ) :
    inc (algebraMap K N) (F.a (i.comp (algebraMap K N)) w) = ∏ τ, F.a i ((y (σ * τ))⁻¹ * w * y τ) := by
  choose y₀ h₀ using exists_act O.basic.1 i
  let g : Gal(N/K) → N →+* Qbar := fun τ => i.comp τ
  have inj : Function.Injective g := fun τ τ' e => AlgEquiv.ext fun x => i.injective (RingHom.congr_fun e x)
  rw [O.transfer _ _ _ i (Function.extend g y y₀) (fun j => ?_) w h.mem]
  · refine (Finset.prod_nbij g (fun τ _ => ?_) inj.injOn (fun j hj => ?_) fun τ _ => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact RingHom.ext fun x => by simp [g]
    · obtain ⟨τ, rfl⟩ := exists_aut (Finset.mem_filter.1 hj).2
      exact ⟨τ, by simp, rfl⟩
    · have : F.act w (g τ) = g (σ * τ) := RingHom.ext fun x => (h (τ x)).symm
      rw [this, inj.extend_apply, inj.extend_apply]
  · by_cases c : ∃ τ, g τ = j
    · obtain ⟨τ, rfl⟩ := c
      rw [inj.extend_apply]
      exact over_iff.1 (hy τ)
    · rw [Function.extend_apply' _ _ _ c, h₀]

theorem norm [IsGalois K N] (O : F.Ok) (hu : u ∈ F.H i) :
    inc (algebraMap K N) (F.a (i.comp (algebraMap K N)) u) = ∏ σ : Gal(N/K), inc (σ : N →+* N) (F.a i u) := by
  choose y hy using over_onto (K := K) (i := i) O.basic.1
  rw [transfer O (over_one.2 hu) y hy, ← Equiv.prod_comp (.inv Gal(N/K))]
  refine Finset.prod_congr rfl fun τ _ => ?_
  simpa using conj O (hy τ⁻¹).inv hu

theorem prod_zpow (A : F.Ab i) {ι : Type} (s : Finset ι) (k : ι → ℤ) (h : ∀ t, w ^ k t ∈ F.H i) :
    w ^ (∑ t ∈ s, k t) ∈ F.H i ∧ ∏ t ∈ s, F.a i (w ^ k t) = F.a i (w ^ ∑ t ∈ s, k t) := by
  induction s using Finset.induction_on with
  | empty => simp [A.one]
  | insert t s n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add, A.mul _ (h t) _ ih.1, ih.2]; exact ⟨mul_mem (h t) ih.1, rfl⟩

theorem logs (g : Subgroup.zpowers σ = ⊤) (τ : Gal(N/K)) : ∃ k : ℕ, σ ^ k = τ :=
  mem_powers_iff_mem_zpowers.2 (g ▸ Subgroup.mem_top τ)

theorem cyc [IsGalois K N] (O : F.Ok) (h : F.Over i w σ) (g : Subgroup.zpowers σ = ⊤) :
    inc (algebraMap K N) (F.a (i.comp (algebraMap K N)) w) = F.a i (w ^ Module.finrank K N) := by
  choose k hk using logs g
  have o : ∀ τ, F.Over i (w ^ k τ) τ := fun τ => by simpa only [hk] using h.pow (k τ)
  have e : ∀ τ, (w ^ k (σ * τ))⁻¹ * w * w ^ k τ = w ^ (-(k (σ * τ) : ℤ) + 1 + k τ) := fun τ => by simp [zpow_add]
  rw [transfer O h _ o]
  simp only [e]
  rw [(prod_zpow (O.basic.2 _ i) _ _ fun τ => ?_).2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Equiv.sum_comp (.mulLeft σ) fun τ => (k τ : ℤ)]
  · simp [← IsGalois.card_aut_eq_finrank]
  · rw [← e]
    exact (over_one (K := K)).1 (by simpa [mul_assoc] using ((o (σ * τ)).inv.mul h).mul (o τ))

def B (σ : Gal(N/K)) : Subgroup (IC N) := (MonoidHom.id (IC N) / (inc (σ : N →+* N)).toMonoidHom).range

theorem isCompact_B : IsCompact (B σ : Set (IC N)) := by
  have c : Continuous fun c => c / inc (σ : N →+* N) c := continuous_id.div' (map_continuous _)
  convert (GaussianFoundations.Ideles.instFacts.5 (isCompact_singleton (x := 0))).image c
  refine Set.ext fun d => ⟨?_, fun ⟨c, _, e⟩ => ⟨c, e⟩⟩
  rintro ⟨c, rfl⟩
  refine ⟨c * GaussianFoundations.Ideles.real N (-GaussianFoundations.Ideles.pos c), by simp [GaussianFoundations.Ideles.pos_mul, GaussianFoundations.Ideles.pos_real], ?_⟩
  have r : ∀ t, inc (σ : N →+* N) (GaussianFoundations.Ideles.real N t) = GaussianFoundations.Ideles.real N t := fun t => by
    rw [inc, (Maass.Legs.ReciprocityClassField.ClassField.exists_class _).choose_spec.2.1, div_self (by exact_mod_cast Module.finrank_pos.ne'), one_mul]
  simp only [map_mul, r, mul_div_mul_right_eq_div]
  rfl

theorem mem_B (h1 : St_ideles) (k : ℕ) (c : IC N) : c / inc ((σ ^ k : Gal(N/K)) : N →+* N) c ∈ B σ := by
  obtain ⟨-, a, b, -⟩ := h1 N N
  induction k with
  | zero => exact (div_eq_one.2 (a c).symm :) ▸ one_mem _
  | succ k ih =>
    have := mul_mem ih (⟨inc ((σ ^ k : Gal(N/K)) : N →+* N) c, rfl⟩ : _ / inc (σ : N →+* N) _ ∈ B σ)
    rw [MonoidHom.id_apply, div_mul_div_cancel, ← b] at this
    rw [pow_succ']
    exact this

theorem ker [IsGalois K N] (h1 : St_ideles) (O : F.Ok) (h : F.Over i w σ) (g : Subgroup.zpowers σ = ⊤) (hu : F.Kills (i.comp (algebraMap K N)) u) :
    u ∈ F.H i ∧ F.a i u ∈ B σ := by
  have A := O.basic.2 _ i
  let S : Subgroup F.W :=
    { carrier := {u | u ∈ F.H i ∧ F.a i u ∈ (B σ : Set (IC N))}
      one_mem' := ⟨one_mem _, A.one ▸ one_mem (B σ)⟩
      mul_mem' a b := ⟨mul_mem a.1 b.1, A.mul _ a.1 _ b.1 ▸ mul_mem (s := B σ) a.2 b.2⟩
      inv_mem' a := ⟨inv_mem a.1, A.inv a.1 ▸ inv_mem (s := B σ) a.2⟩ }
  have d : ∀ z ∈ F.H (i.comp (algebraMap K N)), ∃ v ∈ F.H i, ∃ k : ℕ, z = v * w ^ k := fun z hz => by
    obtain ⟨τ, o⟩ := exists_over hz
    obtain ⟨k, rfl⟩ := logs g τ
    exact ⟨_, (over_one (K := K)).1 (by simpa using o.mul (h.pow k).inv), k, by simp⟩
  refine Subgroup.topologicalClosure_minimal _ (t := S) (Subgroup.commutator_le.2 fun z hz z' hz' => ?_) (A.isCompact isCompact_B).isClosed (((O.basic.2 _ _).ker u).1 hu)
  obtain ⟨v, hv, k, rfl⟩ := d z hz
  obtain ⟨v', hv', l, rfl⟩ := d z' hz'
  have e : ⁅v * w ^ k, v' * w ^ l⁆ = v * (w ^ k * v' * (w ^ k)⁻¹) * ((w ^ l * v * (w ^ l)⁻¹)⁻¹ * v'⁻¹) := by rw [commutatorElement_def]; group
  have a := conj_mem (h.pow k) hv'
  have b := conj_mem (h.pow l) hv
  rw [e]
  refine ⟨mul_mem (mul_mem hv a) (mul_mem (inv_mem b) (inv_mem hv')), ?_⟩
  rw [A.mul _ (mul_mem hv a) _ (mul_mem (inv_mem b) (inv_mem hv')), A.mul _ hv _ a, A.mul _ (inv_mem b) _ (inv_mem hv'), A.inv b, A.inv hv',
    conj O (h.pow k) hv', conj O (h.pow l) hv, mul_mul_mul_comm, ← div_eq_mul_inv, ← div_eq_mul_inv, ← inv_div (F.a i v')]
  exact mul_mem (s := B σ) (mem_B h1 ..) (inv_mem (mem_B h1 ..))
end NormsAndConjugation

theorem s_rules (h1 : St_ideles) : St_rules := fun _ O _ _ _ _ _ _ _ _ _ => ⟨fun _ => NormsAndConjugation.norm O, fun _ _ h => ⟨fun _ => NormsAndConjugation.conj O h, fun g =>
  ⟨NormsAndConjugation.cyc O h g, fun _ hu => (NormsAndConjugation.ker h1 O h g hu).imp_right fun ⟨c, e⟩ => ⟨c, e.symm⟩⟩⟩⟩

end GeneralLinearForms.WeilForms
