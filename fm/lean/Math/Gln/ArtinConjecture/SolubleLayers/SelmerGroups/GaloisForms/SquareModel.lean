import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.RelaxedCount

namespace ArtinSoluble.Lines
open Matrix

variable {p : ℕ} {A R N ι ι' ν m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup N] [Module R N]
  [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype n'] {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R}
  {S T Z : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → R} {z z' : Place p}
  [Fact p.Prime] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Fintype ι]

section Stage
open Net Model
open scoped Lovasz

variable {κ Λ Λ' : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Ring Λ] [Ring Λ']

variable (κ Q) in
noncomputable def kosRows (r : K.toSubgroup → Λ) : Matrix ι ((κ ⊕ ι) ⊕ ι) Λ := of fun i j =>
  (if j = .inr i then r (inK K (Q i).τ) - 1 else 0) - if j = .inl (.inr i) then r (inK K (Q i).φ) - 1 else 0

theorem map_kosRows (f : Λ →+* Λ') (r : K.toSubgroup → Λ) (i j) :
    f (kosRows Q κ r i j) = kosRows Q κ (fun g => f (r g)) i j := by simp [kosRows, apply_ite f]

theorem mvec_koszulRows_eq_zero_iff [Module Λ N] (r : K.toSubgroup →* Λ) (x : _ → N) :
    mvec (kosRows Q κ r) x = 0 ↔ ∀ i, (x (.inl (.inr i)), x (.inr i)) ∈ (kos (Q i) (act N r)).ker := by
  simp only [funext_iff, mem_kos]
  refine forall_congr' fun i => Iff.trans ?_ eq_comm
  simp [mvec, kosRows, sub_smul, -Fintype.sum_sum_type, sub_eq_zero]

variable (K Q z) in
noncomputable abbrev kosIdx (t : κ → Place p × Place p) : (κ ⊕ ι) ⊕ ι → Place p × Place p :=
  Sum.elim (Sum.elim t fun i => (z, inK K (Q i).τ • z)) fun i => (z, inK K (Q i).φ • z)

theorem exists_stageModel (hb : IsBalanced E K S Z) (hQ : IsNew K S Q) (hz : z ∈ Z) {H : Subgroup K.toSubgroup}
    (hI : inertiaOff K.toSubgroup (S ∪ primes K Q) ⊆ H) (s : Stage H) (t : κ → Place p × Place p) {e}
    (he : e = Eqns.symbol (inertiaOff K.toSubgroup (S ∪ primes K Q)) Z)
    (ht : ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ K.toSubgroup X), s.Mod p π →
      ∀ b, e.Sol ℤ (fun g => π g) b → (∀ j, b (t j) = 0) → b = 0) :
    ∃ (B : Matrix (κ ⊕ ι) _ _) (u : _), ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ K.toSubgroup X), s.Mod p π →
      ModelsOn π {b | e.Sol ℤ (fun g => π g) b} (fromRows B (kosRows Q κ (MonoidAlgebra.of ℤ K.toSubgroup))) u ∧
      ModelsOn π {b | e.Sol ℤ (fun g => π g) b}
        (fromRows (fromRows B (kosRows Q κ (MonoidAlgebra.of ℤ K.toSubgroup))) (of (u ∘ kosIdx K Q z t) - 1)) u := by
  obtain ⟨Λ, _, _, f, hf⟩ := exists_stageRing p s
  have hF : ∀ (M : Type) [AddCommGroup M] [Module Λ M],
      fam e (onG f) M = symbols ℤ (act M (onG f)) (inertiaOff K (S ∪ primes K Q)) Z := fun M _ _ => by
    subst he; ext b; exact Eqns.sol_symbol (π := act M (onG f))
  obtain ⟨B, u, P, hu⟩ := LineModel.exists_relations (l := κ ⊕ ι)
    (hf.isLE (e := e) (t := kosIdx K Q z t) fun X _ π hπ b a h0 => ht X π hπ b a fun j => h0 (.inl (.inl j)))
    (kosRows Q κ (onG f)) (fun M _ _ _ b a => (mvec_koszulRows_eq_zero_iff _ _).2 fun i =>
      mem_kos.2 (rel (IsSymbol.cocycle ((hF M).le a) (stable hb.stable) hz) (hQ.deep i)).symm) fun M _ _ _ T => by
    have u2 := fun g hg => (hf.mod (M ⧸ T)).trivial g (s.le (hI hg))
    have := finite_symbols (balanced_relaxed hb Q) (isFin_of_mod (hf.mod (M ⧸ T))) u2
    have c := card_lifted hb hQ hz (isFin_of_mod (hf.mod M)) (isFin_of_mod (hf.mod (M ⧸ T)))
      (fun g hg => (hf.mod M).trivial g (s.le (hI hg))) u2 T.mkQ.toAddMonoidHom T.mkQ_surjective fun _ _ => rfl
    obtain ⟨r, hr⟩ := LineModel.exists_retract T.mkQ.toAddMonoidHom
    refine le_trans ?_ ((Nat.mul_le_mul_right (Nat.card (κ → T.mkQ.toAddMonoidHom.ker)) c).trans_eq ?_)
    · rw [← Nat.card_prod]
      refine Nat.card_le_card_of_injective (fun x => (⟨(⟨x.2.2.choose, (hF (M ⧸ T)).le x.2.2.choose_spec.1⟩,
        fun i => ⟨_, (mvec_koszulRows_eq_zero_iff _ _).1 x.2.1 i⟩), fun i => ⟨x.2.2.choose_spec.2 (.inl (.inr i)),
        x.2.2.choose_spec.2 (.inr i)⟩⟩, fun j => r (x.1 (.inl (.inl j))))) fun x y h => ?_
      ext ((j | i) | i)
      · exact hr _ _ ((x.2.2.choose_spec.2 _).symm.trans (Eq.trans (congrArg (·.1.1.1.1 (t j)) h)
          (y.2.2.choose_spec.2 (.inl (.inl j))))) (congrArg (·.2 j) h)
      · exact congrArg (fun v => (v.1.1.2 i).1.1) h
      · exact congrArg (fun v => (v.1.1.2 i).1.2) h
    · have : Nat.card T.mkQ.toAddMonoidHom.ker = Nat.card T :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => Submodule.Quotient.mk_eq_zero T)
      rw [hF, Nat.card_fun, Nat.card_fun, this, Nat.card_sum]; ring
  have P' : FinModel.FinPresents (fam e (onG f))
      (fromRows (fromRows B (kosRows Q κ (onG f))) (u.submatrix (kosIdx K Q z t) id - 1)) u := fun M _ _ _ => by
    convert P M using 1
    refine Set.ext fun x => (rows_eq_zero _ _ x).trans (and_iff_left_of_imp fun hx j => ?_)
    simpa [mvec, sub_smul, Matrix.one_apply, -Fintype.sum_sum_type, sub_eq_zero] using hu M x hx j
  obtain ⟨i, hi⟩ := hf.surj.hasRightInverse
  refine ⟨B.map i, fun t j => i (u t j), fun X _ π hπ => ⟨hf.modelsOn P ?_ (fun _ _ => hi _) hπ,
    hf.modelsOn P' ?_ (fun _ _ => hi _) hπ⟩⟩
  · rintro (a | a) j
    exacts [hi _, map_kosRows f _ a j]
  · rintro ((a | a) | a) j
    exacts [hi _, map_kosRows f _ a j, by simp [hi _, Matrix.one_apply]]

end Stage

theorem exists_koszulModel (hb : IsBalanced E K S Z) (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q) (hz : z ∈ Z) :
    ∃ (k : Type) (_ : Fintype k) (s f : ι → k) (D : Matrix (k × ν) (k × ν) R) (u : _), Function.Injective f ∧
      Presents (ρ.H1 A (S ∪ primes K Q) Z) D u ∧
      (∀ i (x : k × ν → R), (fun a => (D *ᵥ x) (f i, a)) =
        (ρ (inK K (Q i).τ) - 1) *ᵥ (fun a => x (f i, a)) - (ρ (inK K (Q i).φ) - 1) *ᵥ fun a => x (s i, a)) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] (x : k × ν → N), mvec D x = 0 → ∀ i,
        mvec (u (z, inK K (Q i).τ • z)) x = (fun a => x (s i, a)) ∧
        mvec (u (z, inK K (Q i).φ • z)) x = fun a => x (f i, a) := by
  classical
  have hI : inertiaOff K.toSubgroup (S ∪ primes K Q) ⊆ MonoidHom.ker ρ := hρ.unr
  obtain ⟨T, hT⟩ := Net.Eqns.exists_determining _ (hρ.cont.virtProP hρ.p_mem)
    (Model.counts_balanced (balanced_relaxed hb Q) hI).left
  choose B u h1 h2 using fun s => exists_stageModel hb hQ hz hI s (fun t : T => t) rfl
    fun X _ π hπ b a h0 => hT s X π hπ b a fun t ht => h0 ⟨t, ht⟩
  have P := Net.Eqns.IsModel.presents (F := ρ.H1 A (S ∪ primes K Q) Z) h1 (Model.bounded_of_primeSet _ hb.isPrimeSet)
    hρ.cont hρ.p_mem le_rfl fun _ _ _ _ _ _ => Net.Eqns.sol_symbol
  have P' := Net.Eqns.IsModel.presents (F := ρ.H1 A (S ∪ primes K Q) Z) h2 (Model.bounded_of_primeSet _ hb.isPrimeSet)
    hρ.cont hρ.p_mem le_rfl fun _ _ _ _ _ _ => Net.Eqns.sol_symbol
  refine ⟨(T ⊕ ι) ⊕ ι, inferInstance, fun i => .inl (.inr i), .inr, _, _, Sum.inr_injective, P, fun i x => ?_,
    fun N _ _ _ _ x hx i => ?_⟩
  · have o : ∀ g, ρ.alg (.of ℤ _ g) = ρ g := fun g => by simp [MatRep.alg]
    ext a
    simp only [mulVec, dotProduct, MatRep.limMat, of_apply, fromRows_apply_inr, MatRep.lim_const, map_kosRows, o, Pi.sub_apply]
    simp only [kosRows, of_apply]
    generalize ρ (inK K (Q i).τ) - 1 = α, ρ (inK K (Q i).φ) - 1 = β
    have k : ∀ (c : Prop) [Decidable c] (α : Matrix ν ν R) b, (if c then α else 0) a b = if c then α a b else 0 := by
      intros; split_ifs <;> rfl
    simp [Fintype.sum_prod_type, sub_mul, k, -Fintype.sum_sum_type]
  obtain ⟨y, hy, e⟩ := (P' N).surjOn ((P N).mapsTo hx)
  obtain rfl : y = x := (P N).injOn (funext fun j => congrFun hy (.inl j.1, j.2)) hx e
  suffices ∀ j, mvec (ρ.limRow A (Net.stages _) fun s => u s (kosIdx K Q z (fun t : T => t) j)) y = fun a => y (j, a) from
    ⟨this (.inl (.inr i)), this (.inr i)⟩
  intro j; funext a
  have k : ∀ (v : Net.Stage (MonoidHom.ker ρ) → MonoidAlgebra ℤ K.toSubgroup) (j' : ((T ⊕ ι) ⊕ ι) × ν),
      ρ.lim A (Net.stages _) (fun s => v s - (1 : Matrix _ _ (MonoidAlgebra ℤ K.toSubgroup)) j j'.1) a j'.2 =
        ρ.lim A (Net.stages _) v a j'.2 - if (j, a) = j' then 1 else 0 := fun v j' => by
    have : ∀ c, ρ.lim A (Net.stages _) (fun s => v s - c) = ρ.lim A (Net.stages _) v - ρ.lim A (Net.stages (MonoidHom.ker ρ)) fun _ => c :=
      fun c => (hρ.cont.limHom hρ.p_mem _).map_sub v fun _ => c
    rw [this, MatRep.lim_const]
    by_cases h : j = j'.1 <;> simp [Matrix.one_apply, Prod.ext_iff, h]
  simpa [mvec, MatRep.limMat, MatRep.limRow, k, sub_smul, sub_eq_zero] using congrFun hy (.inr j, a)

end ArtinSoluble.Lines
