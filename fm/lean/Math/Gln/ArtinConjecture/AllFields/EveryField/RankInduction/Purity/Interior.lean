import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InteriorLemmas.IndependentForms
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem jump (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (B : Type) [CommRing B] [IsCNL B] (g : 𝒰 O D.K n →+* B) δ (𝔮 : Ideal B), IsLocalHom g → Cond.all O n {} S ≤ RingHom.ker g →
    Numbers S ((uS O D.K n).dat.map g) δ → 𝔮.IsPrime → 𝔮.comap g ≤ 𝔶 → (∀ j, g ((uS O D.K n).t j) ∈ 𝔮) →
    (∀ v ∈ S.primes, ¬ Wild v → ∀ i, (δ i (S.loc v.place (frob v))).1 - g (((uS O D.K n).x (frob v)).y i i) ∈ 𝔮) →
    ∀ (J : Finset (Fin (n + 1))) (V : Set S.H), V ⊆ S.U → (∀ a ∈ S.U, S.part {v | Wild v.1} a = 1 → a ∈ V) →
      sat (.span ((fun a => ∏ i ∈ J, (δ i a).1 - 1) '' V)) 𝔮 = sat (.span ((fun j => g ((uS O D.K n).t j)) '' {j | ¬ (j.castSucc ∈ J ↔ j.succ ∈ J)})) 𝔮 := by
  filter_upwards [high_le (TriangularConjugateMinors.far_jump y), high_le TriangularConjugateMinors.far_cls] with S H cl B _ _ g δ 𝔮 _ all N q le t ord J V sub sup
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R), IsLocalization.AtPrime R 𝔮 ∧ IsLocalRing R :=
    ⟨Localization.AtPrime 𝔮, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have res (a) : residue R (algebraMap B R a) = 0 ↔ a ∈ 𝔮 := (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 a)
  have st (I : Ideal B) : sat I 𝔮 = (I.map (algebraMap B R)).comap (algebraMap B R) :=
    Ideal.ext fun a => (mem_sat q).trans (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl R I a).symm
  have all : Cond.all O n {} S ≤ RingHom.ker ((algebraMap B R).comp g) := fun a m => (congrArg (algebraMap B R) (all m)).trans (map_zero _)
  have : IsLocalHom (data O D.K n).toRingHom := ⟨(Ser.isLocalHom_ser (data O D.K n)).1⟩
  have N' : Numbers S ((uT O D.K n).map (g.comp (data O D.K n).toRingHom)) δ := by rwa [TriangularConjugateMinors.dat_eq, Sol.dat_map]
  rw [st, st]
  refine congrArg _ (eq_of_forall_ge_iff fun I => ?_)
  simp only [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.image_subset_iff]
  refine .trans ((Function.Surjective.forall TriangularConjugateMinors.toH_surjective₂).trans (forall₂_congr fun x _ => ?_)) (H R ((algebraMap B R).comp g) (fun v x i => algebraMap B R (δ i (S.loc v.1.place x.1)))
    (fun a m => le ((res _).1 m)) (funext fun j => (res _).2 (t j)) all (fun v => ⟨fun w x i => congrArg (algebraMap B R) (N.wild ⟨v, w⟩ x i), fun w =>
      ⟨(TriangularConjugateMinors.eig (le_sup_left.trans all) N' ⟨v, w⟩ v.2 (deep_of_mem (cl v w))).2 B (.id B) _ (g.comp (data O D.K n).toRingHom) _ Function.injective_id rfl rfl fun _ _ => rfl,
        fun i => (RingHom.sub_mem_ker_iff ((residue R).comp (algebraMap B R))).1 ((res _).2 (ord v v.2 w i))⟩⟩) J I (TriangularConjugateMinors.toH S ⁻¹' V)
    (fun _ m => TriangularConjugateMinors.toH_mem_iff_artin_eq_one.1 (sub m)) fun x a b => sup _ (TriangularConjugateMinors.toH_mem_iff_artin_eq_one.2 b) (TriangularConjugateMinors.part_wild.2 ⟨x, a, rfl⟩))
  rw [Finset.prod_comm]; simp [TriangularConjugateMinors.toH]

theorem interior (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ 𝔭, Btw (Cond.all O n {} S) 𝔭 𝔶 → (∀ j, (uS O D.K n).t j ∉ 𝔭) → Interior S (hecke 𝔭) := by
  obtain ⟨v₀, hv, -⟩ := StableLevel.exists_frob A (wildLev _) (g := 1) (map_one _)
  filter_upwards [high_le (TriangularConjugateMinors.far_jump y), high_le TriangularConjugateMinors.far_cls, high_le (StableLevel.far_mem hv), deep_const y] with S H cl mem const 𝔭 bt nt B _ _ _ β δ _ ker N I con
  obtain ⟨⟨r, pos, lt, card⟩, con⟩ := con
  obtain ⟨R, _, _, f, d, kf, ky, wild, eig, one, rel⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (f : 𝒰 O D.K n →+* R) (d : ∀ v : S.primes, Dec v.1 → Fin (n + 1) → R),
      RingHom.ker f = 𝔭 ∧ RingHom.ker ((residue R).comp f) = 𝔶 ∧ (∀ (v : S.primes) (w : Wild v.1) g i, d v g i = f ((uS O D.K n).δ ⟨v, w⟩ g i)) ∧
      (∀ v : S.primes, ¬ Wild v.1 → TriangularConjugateMinors.Eig f (d v)) ∧ (∀ v i, d v 1 i = 1) ∧ ∀ g, TriangularConjugateMinors.ar S g = 1 → ∏ v, ∏ i ∈ I v, d v (g v) i = 1 := by
    have := y.prime; have := bt.prime
    have ex {Λ : Type} [CommRing Λ] (β : Λ →+* B) : ∃ (M : Type) (_ : CommRing M) (_ : Algebra Λ M) (ι : M →+* B), Algebra.IsIntegral Λ M ∧ Function.Injective ι ∧
        ι.comp (algebraMap _ _) = β ∧ ∀ x, β.IsIntegralElem x → ∃ a, ι a = x :=
      let := β.toAlgebra
      ⟨integralClosure Λ B, inferInstance, inferInstance, algebraMap _ _, inferInstance, Subtype.val_injective, rfl, fun x h => ⟨⟨x, h⟩, rfl⟩⟩
    obtain ⟨M, _, _, ι, _, inj, rfl, int⟩ := ex β
    obtain ⟨R, _, _, f, ψ, kf, ky, e⟩ := TriangularConjugateMinors.exists_val (M := M) (data O D.K n).toRingHom bt.le fun a m => ker ((congrArg ι m).trans ι.map_zero)
    have eig (v : S.primes) (w) := TriangularConjugateMinors.eig (le_sup_left.trans (bt.ge.trans kf.ge)) N ⟨v, w⟩ v.2 (deep_of_mem (cl v w))
    have ex (v : S.primes) (g : Dec v.1) (i) : ∃ a, ι a = δ i (S.loc v.1.place g.1) :=
      if w : Wild v.1 then ⟨algebraMap _ M ((uT O D.K n).δ ⟨v, w⟩ g i), (N.wild ⟨v, w⟩ g i).symm⟩ else int _ ((eig v w).1 g i)
    choose d hd using ex
    have o {a} (h : ι a = 1) : ψ a = 1 := by rw [inj (h.trans ι.map_one.symm), map_one]
    refine ⟨R, _, ‹_›, f, fun v g i => ψ (d v g i), kf, ky, fun v w g i => ?_, fun v w => (eig v w).2 M ι ψ _ _ inj rfl e (hd v),
      fun v i => o (by rw [hd, TriangularConjugateMinors.loc_one, map_one]; rfl), fun g h => ?_⟩
    · rw [← InnerPoints.data_δ]; exact (congrArg ψ (inj ((hd v g i).trans (N.wild ⟨v, w⟩ g i)))).trans (RingHom.congr_fun e _)
    · simp only [← map_prod]
      exact o (by simpa only [map_prod, hd, Units.coe_prod, Units.val_one] using congrArg Units.val ((TriangularConjugateMinors.prod_torusElementOfFamily_toH δ I g).symm.trans (con _ (TriangularConjugateMinors.toH_mem_iff_artin_eq_one.2 h))))
  have z : residue R ∘ f ∘ (uS O D.K n).t = 0 := funext fun j => ky.ge (TriangularConjugateMinors.t_mem y j)
  have l : sols O n S ≤ 𝔭 := le_sup_left.trans bt.ge
  have ex (v : S.primes) : ∃ σ : Equiv.Perm (Fin (n + 1)), (TriangularConjugateMinors.Sorted f fun g i => d v g (σ i)) ∧
      ∀ g ∈ TriangularConjugateMinors.tame S, ∀ i, residue R (d v (g v) (σ i)) = residue R ((TriangularConjugateMinors.rp f (g v)).y i i) := by
    by_cases w : Wild v.1
    · exact ⟨1, ⟨wild v, absurd w⟩, fun g m i => by simp [show g v = 1 from m v w, one, TriangularConjugateMinors.pointRep_one₂ (l.trans kf.ge)]⟩
    · exact (TriangularConjugateMinors.exists_sort y ky.le z (cl v w) (eig v w)).imp fun σ h => ⟨⟨(absurd · w), fun _ => ⟨h.1, h.2 _⟩⟩, fun g _ => h.2 _⟩
  choose σ srt res using ex
  obtain ⟨J, card, rel⟩ : ∃ J : S.primes → Finset (Fin (n + 1)), (∀ v, (J v).card = r) ∧ ∀ g, TriangularConjugateMinors.ar S g = 1 → ∏ v, ∏ i ∈ J v, d v (g v) (σ v i) = 1 :=
    ⟨fun v => (I v).map (σ v).symm.toEmbedding, fun v => (Finset.card_map _).trans (card v), fun g h => by simpa using rel g h⟩
  have const := const J ⟨r, pos, lt, card⟩ fun a u w => by
    obtain ⟨g, m, rfl⟩ := TriangularConjugateMinors.part_wild.1 w
    have l : sols O n S ≤ RingHom.ker ((residue R).comp f) := (l.trans bt.le).trans ky.ge
    choose ω hω using fun i => TriangularConjugateMinors.descend (S := S) (fun g => (TriangularConjugateMinors.rp ((residue R).comp f) g).y i i)
      (fun _ _ => by rw [TriangularConjugateMinors.pointRep_mul₂ l, show (residue R).comp f ∘ _ = 0 from z]; exact TriangularConjugateMinors.orderMul_zero_diag ..) fun _ k => by simp [TriangularConjugateMinors.pointRep_eq_one_of_mem_pKer l k]
    have e := TriangularConjugateMinors.prod_torusElementOfFamily_toH (fun i => (ω i).comp S.art.toMonoidHom) J g
    refine (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (ky.le ((RingHom.sub_mem_ker_iff _).2 ?_))
    rw [map_one, ← (residue R).map_one, ← rel g (TriangularConjugateMinors.toH_mem_iff_artin_eq_one.1 u)]
    simp only [map_prod, res _ g m]
    exact (Finset.prod_congr rfl fun i _ => (hω i _).symm.trans (congrArg (ω i) (S.toCl_out _))).trans
      (e.trans (Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => (congrArg (ω i) (TriangularConjugateMinors.artin_loc_eq_toCl v (g v))).trans (hω i _)))
  have jp := (H R f _ ky.le z (bt.ge.trans kf.ge) srt (J ⟨v₀, mem⟩) ⊥ {g | g ∈ TriangularConjugateMinors.tame S ∧ TriangularConjugateMinors.ar S g = 1} (fun _ m => m.2) fun _ => And.intro).1 fun g m =>
    Ideal.mem_bot.2 <| sub_eq_zero.2 <| .trans (Finset.prod_congr rfl fun v _ => by
      by_cases w : Wild v.1
      · simp [show g v = 1 from m.1 v w, one]
      · rw [const v ⟨v₀, mem⟩ w (deep_of_mem hv).not_wild]) (rel g m.2)
  have same (i : Fin (n + 1)) : 0 ∈ J ⟨v₀, mem⟩ ↔ i ∈ J ⟨v₀, mem⟩ := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (by_contra fun h => nt j (kf.le (jp j h)))
  obtain ⟨i, m⟩ := Finset.card_pos.1 (pos.trans_eq (card ⟨v₀, mem⟩).symm)
  rw [← card ⟨v₀, mem⟩, Finset.eq_univ_of_forall fun k => (same k).1 ((same i).2 m)] at lt
  simp at lt

end ArtinAllFields.EF.RankInduction₂.Purity₃
