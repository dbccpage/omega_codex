import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.LinePassage
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Moving
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
noncomputable section
namespace ArtinSoluble.G
open R Char
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι σ : Type} {χ χ' η : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {F : Set (Place p)}

theorem Char.conj_c_iff (hL : IsFld D L) (x : 𝔾 p) : D.c * x * D.c⁻¹ ∈ L ↔ x ∈ L :=
  ⟨fun h => (conj_iff (hL.reached.N_le D.c_sq) x).1 (by simpa [mul_assoc] using hL.conj_mem _ h), hL.conj_mem x⟩

theorem Char.mark_φ_c (hL : IsFld D L) {v' g} (l : Line D v) (u : v.I ≤ L) (l' : Line D v') (u' : v'.I ≤ L) (hg : g ∈ L)
    (e : g • v' = D.c • v) : D.c * (C.mark L v).φ * D.c⁻¹ = g * (C.mark L v').φ * g⁻¹ := by
  have le := hL.reached.le_K
  rw [← (mark_φ_smul le l (l.smul D.conjugation_mem_conjugationFixedField) u D.conjugation_mem_conjugationFixedField (conj_c_iff hL)).2, ← e,
    (mark_φ_smul le l' (l'.smul (D.setting_le_conjugationFixedField (le hg))) u' (D.setting_le_conjugationFixedField (le hg)) (conj_iff hg)).2]

theorem Char.exists_coords [Finite ι] [DecidableEq ι] (hL : IsFld D L) (hw : Lines D L w c) (hF : Bdd F) {𝒜} (h𝒜 : Thick L 𝒜) :
    ∃ S, IsLevel L S ∧ ∃ a : ι → Cl L.toSubgroup S →* Multiplicative ℤ_[p],
      (∀ i j, a i (cl _ S (C.mark L (w j)).φ) = .ofAdd (if i = j then 1 else 0)) ∧
      (∀ i, ∀ g ∈ L, a (c i) (cl _ S (D.c * g * D.c⁻¹)) = a i (cl _ S g)) ∧
      ∀ v : Place p, (∀ i, ∀ g ∈ v.I, g ∈ L → a i (cl _ S g) = 1) ∨
        v ∉ pPlaces p ∧ New (F ∪ Set.range w) v ∧ ∃ v' : Place p, v ∈ v'.prime L ∧ ∃ x ∈ 𝒜, x ∈ v'.D := by
  have le := hL.reached.le_K
  have inv := hw.invol hL
  have fr := fun i => (Ctx.mark_isDeep (C := C) le (hw.line i) (hw.unram i)).isFrob
  have hT := ((isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ (S := F ∪ Set.range w)
    (by rw [Set.image_union]; exact hF.union ((Set.finite_range w).image _)))).mono (L := L.toSubgroup) le_top
  have h2 := h𝒜.inter (h𝒜.conj (conj_c_iff hL))
  obtain ⟨Q, hQ, -, hO⟩ := Aux.exists_onto D.p_ne_two (D.K_complex.mono le) hT (.of_dense h2.dense)
  obtain ⟨f, hf⟩ := hO.frob_basis w _ fr (fun i => .inr ⟨_, .inr ⟨i, rfl⟩, 1, trivial, one_smul _ _⟩)
    (fun i j g hg e => hw.distinct i j ⟨g, hg, e⟩) le_rfl
  obtain ⟨S, hS, hQS⟩ : ∃ S, IsLevel L S ∧ ∀ (g : 𝔾 p) v, g • v ∈ Q → v ∈ S :=
    ⟨_, ((isLevel_pPlaces ⊤).union (isPrimeSet_primesOf ⊤ hQ.primeSet.finite)).mono le_top,
      fun g v h => .inr ⟨_, h, g⁻¹, trivial, by simp⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[p], t * (2 : ℕ) = 1 := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes hp.out Nat.prime_two).2 D.p_ne_two))).exists_left_inv
  have sub : Q ⊆ S := fun v h => hQS 1 v (by rwa [one_smul])
  have cm : ∀ x ∈ L.toSubgroup, D.c * x * D.c⁻¹ ∈ L.toSubgroup := hL.conj_mem
  obtain ⟨a, ha⟩ : ∃ a : ι → Cl L.toSubgroup S →* Multiplicative ℤ_[p], ∀ i, ∀ g ∈ L, a i (cl _ S g) =
      .ofAdd (t * ((f (cl _ Q g)).toAdd i + (f (cl _ Q (D.c * g * D.c⁻¹))).toAdd (c i))) :=
    ⟨fun i => .mk' (fun x => .ofAdd (t * ((f (Cl.map le_rfl sub x)).toAdd i +
      (f (Cl.conj D.c cm (hQS D.c) x)).toAdd (c i)))) fun x y => by
        simp only [map_mul, toAdd_mul, Pi.add_apply, ← ofAdd_add]; exact congrArg _ (by ring),
      fun i g hg => by rw [MonoidHom.mk'_apply, Cl.map_cl _ _ hg, Cl.conj_cl _ _ hg]⟩
  have cj : ∀ {g x}, g ∈ L → x ∈ L → cl L.toSubgroup Q (g * x * g⁻¹) = cl _ Q x := fun {g x} hg hx => by
    lift g to L.toSubgroup using hg
    lift x to L.toSubgroup using hx
    exact (cl_coe (g * x * g⁻¹)).trans (by simp)
  refine ⟨S, hS, a, fun i j => ?_, fun i g hg => ?_, fun v => or_iff_not_imp_right.2 fun n i g hI hg => ?_⟩
  · obtain ⟨g, hg, e⟩ := hw.conj j
    rw [ha _ _ (fr j).1, mark_φ_c hL (hw.line _) (hw.unram _) (hw.line _) (hw.unram _) hg e, cj hg (fr _).1, hf, hf]
    by_cases e : i = j
    · simpa [e, one_add_one_eq_two] using ht
    · simp [e, inv.injective.ne e]
  · rw [ha _ _ hg, ha _ _ (hL.conj_mem g hg), inv i, add_comm, ← cj (hL.reached.N_le D.c_sq) hg]
    simp only [mul_inv_rev, mul_assoc]
  · have key : ∀ k : 𝔾 p, (∀ x, k * x * k⁻¹ ∈ L ↔ x ∈ L) → (∀ x ∈ 𝒜, D.c⁻¹ * x * D.c ∈ 𝒜 → k⁻¹ * x * k ∈ 𝒜) → k • v ∉ Q := by
      intro k hk hA m
      obtain ⟨q, -, ⟨y, hy, e⟩, o, -, -, h⟩ := hQ.frob _ m
      have av := hQ.avoid _ m k⁻¹
      rw [inv_smul_smul] at av
      exact n ⟨fun h => av (.inl h), fun x hx e => av (.inr ⟨x, hx, (Place.char_eq_iff.1 e).imp fun _ h => ⟨trivial, h⟩⟩),
        k⁻¹ • q.w, ⟨k⁻¹ * y * k, (hk _).1 (by simpa [mul_assoc] using hy), by simp [mul_smul, e]⟩, _, hA _ (h h2.1).1 (h h2.1).2,
        by simpa using (Place.conj_mem_D_smul (g := k⁻¹)).2 o.isFrob.mem_D⟩
    rw [ha _ _ hg, cl_eq_one_of_mem_I (key D.c (conj_c_iff hL) fun _ _ => id) (Place.conj_mem_I_smul.2 hI),
      cl_eq_one_of_mem_I (key 1 (by simp) (by simp +contextual)) (by rwa [one_smul])]
    simp

namespace Ctx

theorem Through.smul (h : C.Through L χ v) (hL : L ≤ D.K) (hχ : C.IsChar' L χ) {g} (hg : g ∈ L) : C.Through L χ (g • v) := by
  have l := h.line.smul (D.setting_le_conjugationFixedField (hL hg))
  obtain ⟨e1, e2⟩ := mark_φ_smul (C := C) hL h.line l h.unram (D.setting_le_conjugationFixedField (hL hg)) (conj_iff hg)
  refine ⟨l, I_smul_le (conj_iff hg) h.unram, fun x a b => ?_, ?_⟩
  · rw [← conj' hχ (inv_mem hg) b, inv_inv]
    exact h.unr _ (Place.mem_I_smul.1 a) (h.unram (Place.mem_I_smul.1 a))
  · rw [e1, e2, C.root_smul h.line g (hL hg), conj' hχ hg (mark_isDeep hL h.line h.unram).isFrob.1, h.eq]

theorem Anti.through (h : C.Anti L χ) (hχ : C.IsTwist L χ) (hL : IsFld D L) (l : Line D v) (u : v.I ≤ L) (i : Inert D L v) : C.Through L χ v := by
  refine ⟨l, u, hχ.unr v i, ?_⟩
  obtain ⟨g, hg, e⟩ := i
  have m := (mark_isDeep (C := C) hL.reached.le_K l u).isFrob.1
  rw [eq_one_of_sq D.p_ne_two (C.root_oneUnit l), eq_one_of_sq D.p_ne_two (hχ.1.oneUnit _ m), one_pow, one_mul]
  · rw [mul_eq_one_iff_eq_inv, ← h _ m, mark_φ_c hL l u l u hg e, conj' (.inl hχ.1) hg m]
  · rw [mul_eq_one_iff_eq_inv, ← C.root_c l, ← e, C.root_smul l g (hL.reached.le_K hg)]

theorem exists_dense [Finite σ] (hL : Reached D L) {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.IsChar' L (χ s) ∧ C.Nondeg L (χ s)) :
    ∃ 𝒜 : Set (𝔾 p), IsOpen 𝒜 ∧ ((L.toSubgroup ⊓ epsKer p : Subgroup _) : Set (𝔾 p)) ⊆ closure (𝒜 ∩ (L.toSubgroup ⊓ epsKer p : Subgroup _)) ∧
      ∀ g ∈ 𝒜, g ∈ L ∧ D.IsNontrivialInGamma g ∧ ∀ v : Place p, g ∈ v.D → ∀ s, C.Moves L (χ s) v :=
  (exists_thick hL.le_K hL.rot_surj h).imp fun _ e => ⟨e.1.1, e.1.dense, e.2⟩

theorem exists_twist [Finite ι] [Finite σ] (hL : IsFld D L) (hw : Lines D L w c) (u : ι → C.Oˣ) (hu : ∀ i, C.OneUnit (u i)) (hF : Bdd F)
    {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.IsChar' L (χ s) ∧ C.Nondeg L (χ s)) :
    ∃ ν, C.IsTwist L ν ∧ (∀ i, C.Unr L ν (w i) ∧ ν (C.mark L (w i)).φ = u i) ∧
      (∀ v, C.Unr L ν v ∨ D.Good v ∧ New F v ∧ ∀ s, C.Moves L (χ s) v) ∧
      ((∀ i, u (c i) = (u i)⁻¹) → C.Anti L ν) ∧ ((∀ i, u (c i) = u i) → C.IsReal L ν) ∧
      ∀ (n : ℕ) (I : Ideal C.O), (∀ i, (u i : C.O) ^ n - 1 ∈ I) → ∀ g, (ν g : C.O) ^ n - 1 ∈ I := by
  classical
  have := Fintype.ofFinite ι
  have le := hL.reached.le_K
  obtain ⟨𝒜, t, h𝒜⟩ := exists_thick le hL.reached.rot_surj h
  obtain ⟨S, hS, a, a1, a2, a3⟩ := Char.exists_coords (C := C) hL hw hF t
  choose ψ sm hψ using fun i => exists_pow (hu i)
  let ν : C.UnitValuedFunctions := fun g => ∏ i, ψ i (a i (cl _ S g))
  have ram : ∀ v, C.Unr L ν v ∨ D.Good v ∧ New (F ∪ Set.range w) v ∧ ∀ s, C.Moves L (χ s) v := fun v => by
    refine (a3 v).imp (fun e g x y => by simp [ν, e _ g x y]) ?_
    rintro ⟨n1, n2, v, ⟨g, hg, rfl⟩, x, hx, hv⟩
    exact ⟨(D.good_smul (D.K_le_F (le hg))).2 ⟨Place.smul_mem_pPlaces.not.1 n1, x, hv, (h𝒜 x hx).2.1⟩, n2,
      fun s => ((h𝒜 x hx).2.2 v hv s).smul le (h s).1 hg⟩
  have sym : ∀ n : ℤ, (∀ i, u (c i) = u i ^ n) → ∀ g ∈ L, ν (D.c * g * D.c⁻¹) = ν g ^ n := fun n e g hg => by
    refine ((hw.invol hL).bijective.prod_comp _).symm.trans (.trans (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_zpow _ _ _))
    rw [a2 i g hg]
    exact (sm _).pow_ext (sm i) n (by rw [hψ, hψ, e]) _
  refine ⟨ν, ⟨isChar_iff.2 ⟨S, hS.1, .mk' (fun x => ∏ i, ψ i (a i x)) fun x y => by simp [Finset.prod_mul_distrib],
    HasSmallOneUnitValues.prod (fun i => (sm i).comp (a i)) .univ, fun _ _ => rfl⟩,
    ⟨S, hS, fun g _ e => by simp [ν, fun i => ((a i).isOfFinOrder e).eq_one']⟩,
    fun v i => (ram v).resolve_right fun e => not_inert le (.inr e.1) i⟩,
    fun i => ⟨(ram _).resolve_right fun e => e.2.1 _ (.inr ⟨i, rfl⟩) rfl, by simp [ν, a1, apply_ite, hψ]⟩,
    fun v => (ram v).imp_right fun e => ⟨e.1, fun x hx => e.2.1 x (.inl hx), e.2.2⟩,
    by simpa [Anti] using sym (-1), by simpa [IsReal] using sym 1, fun n I e g => ?_⟩
  simp only [← Ideal.Quotient.mk_eq_one_iff_sub_mem, ν, Units.coe_prod, ← Finset.prod_pow, map_prod] at e ⊢
  exact Finset.prod_eq_one fun i _ => HasSmallOneUnitValues.mk_eq_one (ψ := ψ i ^ n) ((sm i).zpow n) (by simpa [hψ] using e i) (a i (cl _ S g)).toAdd

end Ctx
end ArtinSoluble.G
