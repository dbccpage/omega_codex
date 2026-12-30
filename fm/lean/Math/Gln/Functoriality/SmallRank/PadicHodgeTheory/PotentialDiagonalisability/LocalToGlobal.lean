import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j : Qb →+* Qp p} {n : ℕ} {k k' : Fld}

theorem local_connectedness_laws (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p) (K : LocalLiftingRing.CrystallineQuotientRingExists D) : T.ConnectsRelationProperties where
  crit := LocalLiftingRing.crit' (laws hL) K
  latticesConnectOverExtension₂ := LocalLiftingRing.latticesConnectOverExtension_of_laws (laws hL) K
  trans _ _ _ _ _ _ _ _ := (LocalLiftingRing.liftingRingHypotheses_of_laws (laws hL) K).trans
  res _ _ _ _ _ _ _ _ _ _ _ := (LocalLiftingRing.liftingRingHypotheses_of_laws (laws hL) K).res

theorem exists_dg_eq_of_gen_diagonal (τ : Rep n (Ol p)) : ∃ χ : Fin n → G → (Ol p)ˣ,
    ∀ g d, (gen τ g).val = Matrix.diagonal d → dg χ g = τ g := by
  classical
  refine ⟨fun l g => if h : IsUnit ((τ g).val l l) then h.unit else 1, fun g d e => ?_⟩
  have e2 : (τ g).val = Matrix.diagonal fun l => (τ g).val l l := by
    ext a b
    by_cases h : a = b
    · simp [h]
    · simpa [h, gen] using congrFun (congrFun e a) b
  have u : ∀ l, IsUnit ((τ g).val l l) := Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 (e2 ▸ (τ g).isUnit))
  refine Units.ext (Eq.trans ?_ e2.symm)
  simp [dg, u]

theorem loc_all (h : Ind j P) {Q : G → Prop} (q : ∀ γ ∈ localGaloisComap j k P, Q (res j γ)) :
    ∀ g ∈ loc k P, Q g := fun g hg => by
  obtain ⟨γ, rfl⟩ := res_surj h.max h hg.1
  exact q γ hg

theorem iso_of_eq {A : Type} [CommRing A] {H : Subgroup G} {a b : Rep n A} (e : ∀ g ∈ H, b g = a g) :
    Iso H a b := ⟨1, by simpa using e⟩

theorem sub_fld (h : Ind j P) (k : Fld) [FiniteDimensional ℚ k] {U : Subgroup (Γ p)}
    (hU : IsOpen (U : Set (Γ p))) :
    ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ localGaloisComap j k' P ≤ U :=
  (exact_fld h k U hU).imp fun _ a => ⟨a.1, a.2.1, a.2.2.le.trans inf_le_right⟩

theorem integral_pullback₅ (H : Subgroup (Γ p)) (ρ : Rep n (Ol p)) : IsIntegralRepOn H (localPullbackRep j ρ) :=
  fun _ _ _ _ => mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.prop _)

def Reach (j : Qb →+* Qp p) (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol p)) (b : LRep p n) : Prop :=
  ∃ (τ : Rep n (Ol p)) (k' : Fld), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    (∀ g ∈ localGaloisComap j k' P, localPullbackRep j τ g = b g) ∧ cris n p k' P τ ∧ LocalLiftingRing.simB D n p k' P ρ τ

theorem Reach.conj (hL : T.HodgeTateDeRhamProperties p) (S : T.ConnectsRelationProperties) (h : Ind j P) {ρ : Rep n (Ol p)} {a b : LRep p n}
    (r : Reach j k P ρ a) (s : ConjStep a b) : Reach j k P ρ b := by
  obtain ⟨τ, k₁, l₁, f₁, e, c, sim⟩ := r
  obtain ⟨H, X, ca, -, ib, eb⟩ := s
  obtain ⟨k₂, l₂, f₂, le⟩ := sub_fld h k₁ ca.1.1
  obtain ⟨τ', e'⟩ := push_ex j ((local_properties_restrict_iso hL ca.1.1 le_rfl eb).1 ca).1 ib
  have i : Iso (loc k₂ P) (gen τ) (gen τ') := ⟨X, loc_all h fun γ hγ =>
    (e' γ (le hγ)).trans (by rw [eb γ (le hγ), ← e γ (loc_mono l₂ hγ)]; rfl)⟩
  have c₂ := cris_res hL f₂ (loc_mono l₂) (iso_of_eq fun _ _ => rfl) c
  have c' := cris_res hL f₂ (loc_mono l₂) i c
  obtain ⟨k₃, l₃, f₃, sim'⟩ := S.latticesConnectOverExtension₂ n p k₂ P τ τ' c'.1.at c₂.1.2.2.2 c'.1.2.2.2 i c₂
  exact ⟨τ', k₃, l₁.trans (l₂.trans l₃), f₃, fun g hg => e' g (le (loc_mono l₃ hg)),
    cris_res hL f₃ (loc_mono l₃) (iso_of_eq fun _ _ => rfl) c',
    S.trans n p k₃ P _ _ _ (Ind.mem h) (S.res n p k₁ k₃ P _ _ _ _ f₁ f₃ (loc_mono (l₂.trans l₃))
      (iso_of_eq fun _ _ => rfl) (iso_of_eq fun _ _ => rfl) sim) sim'⟩

theorem Reach.fam (hL : T.HodgeTateDeRhamProperties p) (S : T.ConnectsRelationProperties) (h : Ind j P) {ρ : Rep n (Ol p)} {a b : LRep p n}
    (r : Reach j k P ρ a) (s : FamStep a b) : Reach j k P ρ b := by
  obtain ⟨τ, k₁, l₁, f₁, e, c, sim⟩ := r
  obtain ⟨H, X, 𝒜, r, M, x, y, dom, cl, mem, near, equi, cr, rfl, rfl⟩ := s
  obtain ⟨k₂, l₂, f₂, le⟩ := sub_fld h k₁ (cr x).1.1.1
  have int : ∀ x, IsIntegralRepOn H (r x) := fun x g hg a b => by
    have h2 := IsUltrametricDist.norm_add_le_max
      (((r x g).val - 1) a b) ((1 : Matrix (Fin n) (Fin n) (Qp p)) a b)
    rw [Matrix.sub_apply, sub_add_cancel] at h2
    refine h2.trans (max_le ((near x g hg a b).trans normp_lt.le) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  choose σ hσ using fun x => push_ex j (cr x).1.1 (int x)
  have hσ' : ∀ x, ∀ γ ∈ localGaloisComap j k₂ P, gen (σ x) (res j γ) = r x γ := fun x γ a => hσ x γ (le a)
  have R := fun x => local_properties_restrict_iso hL (isOpen_localGaloisSubgroup h k₂) le (ρ := r x) (ρ' := localPullbackRep j (σ x)) (X := 1)
    fun g hg => by simpa using hσ x g (le hg)
  have c' := fun x => cris_one hL h f₂ ((R x).1 (cr x).1)
  have inj : Function.Injective fun γ : Γ p => (γ : Qp p →+* Qp p).comp j := fun a b e =>
    res_inj j (AlgEquiv.ext fun z => j.injective (by
      rw [res_spec, res_spec]; exact RingHom.congr_fun e z))
  have d' := fun x => deRham_of_one_embedding hL h f₂ ((R x).2.2.1 (cr x).2.1)
    (M := fun j' => M (Function.invFun (fun γ : Γ p => (γ : Qp p →+* Qp p).comp j) j')) fun γ => by
      rw [Function.leftInverse_invFun inj γ]
      exact (((R x).2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (cr x).2.1)).2 _ _).1 ((cr x).2.2 γ)
  have sim' := S.crit n p k₂ k₂ P _ X 𝒜 1 σ (c' x).1.at le_rfl f₂ dom cl
    ⟨fun x => ⟨(c' x).1.2.2.2, loc_all h fun γ hγ => ?_⟩, ⟨_, normp_lt (p := p), fun x x' => loc_all h fun γ hγ a b => ?_⟩,
      fun ε he => ?_⟩ (loc_all h fun γ hγ a b => ?_) (fun x => ⟨d' x, c' x⟩) x y
  · exact ⟨σ y, k₂, l₁.trans l₂, f₂, hσ' y, c' y, S.trans n p k₂ P _ _ _ (Ind.mem h)
      (S.res n p k₁ k₂ P _ _ _ _ f₁ f₂ (loc_mono l₂) (iso_of_eq fun _ _ => rfl)
        (iso_of_eq (loc_all h fun γ hγ => generalLinearGroup_map_injective₃
          ((hσ' x γ hγ).trans (e γ (loc_mono l₂ hγ)).symm))) sim) sim'⟩
  · ext a b
    have h1 := (near x γ (le hγ) a b).trans_lt normp_lt
    rw [← hσ' x γ hγ] at h1
    have h2 : IsLocalRing.residue (Ol p) (((σ x (res j γ)).val - 1) a b) = 0 :=
      res_zero (lt_of_eq_of_lt (congrArg norm (by by_cases e : a = b <;> simp [gen, e])) h1)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h2
    refine h2.trans ?_
    change _ = (1 : Matrix (Fin n) (Fin n) (kl p)) a b
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite (IsLocalRing.residue _), map_one, map_zero]
  · rw [hσ' x γ hγ, hσ' x' γ hγ, ← sub_sub_sub_cancel_right _ _ 1, Matrix.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (near x γ (le hγ) a b) ((norm_neg _).trans_le (near x' γ (le hγ) a b)))
  · obtain ⟨U, oU, hU⟩ := equi ε he
    obtain ⟨N, fN, hN⟩ := res_open j oU
    refine ⟨Gal N, LocalLiftingRing.Gal_nhds N fN, fun g a b => ?_⟩
    obtain ⟨γ, rfl⟩ := res_surj h.max h b.1
    simp only [fun x => hσ' x γ b]
    exact hU γ (hN γ a) (le b)
  · simp only [fun x => hσ' x γ hγ]
    exact mem γ (le hγ) a b

theorem globalPotDiagonalizable_of_local (hP : ∀ (p : ℕ) [Fact p.Prime], T.LocalPotDiagonalizable p) (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p)
    (S : T.ConnectsRelationProperties) : T.GlobalPotDiagonalizable := by
  intro m W hc hs p _ k P ρ _ hm hp _ ⟨k₁, l₁, f₁, c⟩
  rw [hc] at c
  have hL := hL p
  obtain ⟨j, h⟩ := exists_ind hm hp
  obtain ⟨χ, -, -, -, rel⟩ := hP p m _ _ (c.2 j h) (integral_pullback₅ _ _)
  have : ∀ b, Rel (localPullbackRep j ρ) b → Reach j k P ρ b := fun b r => by
    induction r with
    | refl =>
      obtain ⟨k₂, l₂, f₂, s⟩ := S.latticesConnectOverExtension₂ m p k₁ P ρ ρ c.1.at c.1.2.2.2 c.1.2.2.2
        (iso_of_eq fun _ _ => rfl) c
      exact ⟨ρ, k₂, l₁.trans l₂, f₂, fun _ _ => rfl,
        cris_res hL f₂ (loc_mono l₂) (iso_of_eq fun _ _ => rfl) c, s⟩
    | tail _ s ih => exact s.elim (ih.conj hL S h) (ih.fam hL S h)
  obtain ⟨τ, k₂, l₂, f₂, e, c₂, s⟩ := this _ rel
  obtain ⟨ψ, hψ⟩ := exists_dg_eq_of_gen_diagonal τ
  have e' : ∀ g ∈ loc k₂ P, dg ψ g = τ g :=
    loc_all h fun γ hγ => hψ _ _ (congrArg Units.val (e γ hγ))
  have c' := cris_res hL f₂ le_rfl (σ' := dg ψ) (iso_of_eq fun g hg => by rw [gen, gen, e' g hg]) c₂
  refine ⟨k₂, l₂, f₂, ψ, c'.1.2.2.2, by rw [hc]; exact c', ?_⟩
  rw [hs]
  exact S.res m p k₂ k₂ P _ _ _ _ f₂ f₂ le_rfl (iso_of_eq fun _ _ => rfl) (iso_of_eq e') s

end PadicHodge
