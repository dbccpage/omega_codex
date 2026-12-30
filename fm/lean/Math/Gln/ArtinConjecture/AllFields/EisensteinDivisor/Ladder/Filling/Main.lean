import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Uniqueness
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Norm
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Reduction
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [CommRing R'] [IsLocalRing R'] [Algebra A R'] {n : ℕ} {S : F.Lev}
  {x x' : Pt O (S.Tor (n + 1)) R} {γ : Fin (n + 1) → Fin (n + 1) → F.G} {w : Bool → S.primes}
  [CA.IsCNL A] [IsArtinianRing R] {D D' : Dat S n R} {Th : Theory E O}

theorem IsDef.sym {γ'} (h : IsDef A x γ D) (h' : IsDef A x γ' D') : Sym D.t D.x D'.t D'.x := by
  obtain ⟨γ, h, h'⟩ := h.common h'
  obtain ⟨w, hw⟩ := exists_sides S
  obtain ⟨_, k, N, s⟩ := h.exists_normal hw
  obtain ⟨_, k', N', s'⟩ := h'.exists_normal hw
  obtain rfl := k.unique k' N N'
  exact s.euclid s'

theorem exists_def_of_on (C : Th.Carries S n) (h : IsChainPt x.centre) (hA : x.ContOver A) (on : Th.IsPointOfSheet x) :
    ∃ P : GPt F n R, Th.Matches x P ∧ ∃ γ k θ, IsDef A x γ ⟨P.t, P.x, k, θ⟩ := by
  have : CA.IsCNL R := {}
  choose a u ha using fun j : Fin n => h.seed.exists_isT h.large j.succ
  obtain ⟨P, ab, ma, -, f⟩ := C x on h.chain a fun j => ⟨u j, (ha j).2 _ Fin.castSucc_lt_succ (h.chain _ _ rfl)⟩
  obtain ⟨m, nil⟩ := exists_nil R
  let := x.toAlgebra
  replace f : IsFlagged S (S.𝔸 O (n + 1)) P :=
    f (.id R) m fun a k => nil _ (Ideal.le_comap_pow x m (Ideal.pow_right_mono h.seed.eis_le m k))
  exact ⟨P, ma, exists_def h hA { f with
    cont_y := fun i l => isCont_of_over (p_mem h) hA (f.cont_y i l), cont_e := fun j => isCont_of_over (p_mem h) hA (f.cont_e j) } ab⟩

theorem exists_fibre {J : Ideal R} (hJ : J ≤ maximalIdeal R) (e : ∀ μ, x μ - x' μ ∈ J) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsArtinianRing B) (f f' : B →+* R) (_ : IsLocalHom f) (d : R →+* B)
      (z : Pt O (S.Tor (n + 1)) B), z.map f = x ∧ z.map f' = x' ∧ (∀ r, f (d r) = r ∧ f' (d r) = r) ∧
      (∀ a b, f a = f b → f' a = f' b → a = b) ∧ (∀ b, f b - f' b ∈ J) ∧
      ∀ a b, Ideal.Quotient.mk J a = Ideal.Quotient.mk J b → ∃ c, f c = a ∧ f' c = b := by
  let B := AlgHom.equalizer ((Ideal.Quotient.mkₐ R J).comp (.fst R R R)) ((Ideal.Quotient.mkₐ R J).comp (.snd R R R))
  let f : B →+* R := (RingHom.fst R R).comp B.val.toRingHom
  have m (b : B) : b.1.1 - b.1.2 ∈ J := Ideal.Quotient.eq.1 b.2
  obtain ⟨k, nil⟩ := exists_nil R
  have : IsLocalHom f := ⟨fun b u => by
    have : IsNilpotent (algebraMap R B (f b) - b) := ⟨k, Subtype.ext (Prod.ext (nil ((b.1.1 - b.1.1) ^ k) (Ideal.pow_mem_pow (by simp) k))
      (nil _ (Ideal.pow_mem_pow (hJ (m b)) k)))⟩
    simpa using this.neg.isUnit_add_right_of_commute (u.map (algebraMap R B)) (.all _ _)⟩
  have fin : Module.Finite R B := .of_injective B.val.toLinearMap Subtype.val_injective
  exact ⟨B, inferInstance, f.domain_isLocalRing, .of_finite R B, f, (RingHom.snd R R).comp B.val.toRingHom, this, algebraMap R B,
    (RingHom.prod x x').codRestrict B fun μ => Ideal.Quotient.eq.2 (e μ), rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ _ a b => Subtype.ext (Prod.ext a b), m, fun a b e => ⟨⟨(a, b), e⟩, rfl, rfl⟩⟩

theorem sheet_le (P : Th.ComplexesTheorems) (h : IsDef A x γ D) (h' : IsDef A x' γ D') (on : Th.IsPointOfSheet x') {J : Ideal R} (hJ : J ≤ maximalIdeal R)
    (ex : ∀ μ, x μ - x' μ ∈ J) (e : D.map (Ideal.Quotient.mk J) = D'.map (Ideal.Quotient.mk J)) {a : Fin n → S.H}
    (ha : ∀ j, S.IsChartUnit x.centre j.succ (a j)) (ea : ∀ j, ch x j.succ (a j) = ch x' j.succ (a j)) : Th.sheet x ≤ maximalIdeal R * J := by
  obtain ⟨B, _, _, _, f, f', _, d, z, rfl, rfl, hd, inj, sub, glue⟩ := exists_fibre hJ ex
  let := (d.comp (algebraMap A R)).toAlgebra
  obtain ⟨Z, rfl, rfl⟩ : ∃ Z : Dat S n B, Z.map f = D ∧ Z.map f' = D' := by
    choose t ht using fun j => glue (D.t j) (D'.t j) congr(($e).t j)
    choose y hy using fun g i l => glue ((D.x g).y i l) ((D'.x g).y i l) congr((($e).x g).y i l)
    choose c hc using fun g j => glue ((D.x g).e j) ((D'.x g).e j) congr((($e).x g).e j)
    choose k hk using fun v i l => glue (D.k v i l) (D'.k v i l) congr(($e).k v i l)
    choose θ hθ using fun a j => glue (D.θ a j) (D'.θ a j) congr(($e).θ a j)
    refine ⟨⟨t, fun g => ⟨.of (y g), c g⟩, fun v => .of (k v), θ⟩, ?_, ?_⟩ <;> ext <;> simp [ht, hy, hc, hk, hθ]
  have H : IsDef A z γ Z := .of_maps f f' (fun _ => (hd _).1) (fun _ => (hd _).2) inj h h'
  let I : Ideal B :=
    { carrier := {b | f b ∈ maximalIdeal R ∧ f b - f' b ∈ maximalIdeal R * J}
      zero_mem' := by simp
      add_mem' a b := by simp only [Set.mem_setOf, map_add, add_sub_add_comm]; exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
      smul_mem' c b m := by
        simp only [Set.mem_setOf, smul_eq_mul, map_mul]
        exact ⟨Ideal.mul_mem_left _ _ m.1, by convert add_mem (Ideal.mul_mem_mul m.1 (sub c)) (Ideal.mul_mem_left _ (f' c) m.2) using 1; ring⟩ }
  obtain ⟨_, _⟩ := local_quot (I.ne_top_iff_one.2 fun m => m.1 (by simp))
  have K := H.map (Ideal.Quotient.mk I) fun _ => rfl
  have t0 := K.t_zero (a := a) (by rwa [Pt.centre_map] at ha ⊢) fun j => (Ideal.Quotient.eq (I := I) (y := 1)).2
    ⟨by have := (eis_le_iff.1 h.seed.seed.eis_le).2 j.succ _ (ha j).1
        rw [Ideal.mem_comap] at this; rwa [map_sub, map_one] at this ⊢,
      by simp only [map_sub, map_one, sub_sub_sub_cancel_right]; exact (sub_eq_zero.2 (ea j)).symm.subst (zero_mem _)⟩
  have nr : S.Near z := .of_complete H.seed.seed
  have le := (P.on_map_iff h.seed.large nr (.of_complete K.seed.seed)).1
    (K.on_zero t0 ((Ideal.Quotient.eq_zero_iff_mem (a := (p : B))).2 ⟨by rw [map_natCast]; exact p_mem h.seed, by simp⟩) P)
  rw [Ideal.mk_ker] at le
  have z' := on.eq_bot
  rw [(P.atLevel h.seed.large n).sheet_map z f' nr on.near, Ideal.map_eq_bot_iff_le_ker] at z'
  rw [(P.atLevel h.seed.large n).sheet_map z f nr (.of_complete h.seed.seed)]
  exact Ideal.map_le_iff_le_comap.2 fun b m => by simpa [RingHom.mem_ker.1 (z' m)] using (le m).2

theorem IsDef.on (h : IsDef A x γ D) (P : Th.ComplexesTheorems) (C : Th.Carries S n) : Th.IsPointOfSheet x := by
  have : CA.IsCNL R := {}
  have hS := h.seed.large
  have nr : S.Near x := .of_complete h.seed.seed
  have ne := P.sheet_ne_top hS nr
  obtain ⟨_, _⟩ := local_quot ne
  let π := Ideal.Quotient.mk (Th.sheet x)
  choose a _ ha using fun j : Fin n => h.seed.seed.exists_isT hS j.succ
  obtain ⟨x', on, e, ea⟩ := P.exists_lift hS (x := x.map π) (a := a)
    ((P.on_map_iff hS nr (.of_complete (h.map π fun _ => rfl).seed.seed)).2 Ideal.mk_ker.ge) (by rwa [Pt.centre_map])
    (g := π) Ideal.Quotient.mk_surjective (fun j => ch x j.succ (a j) - 1) fun _ => rfl
  have ex (μ) : x μ - x' μ ∈ Th.sheet x := Ideal.Quotient.eq.1 congr($e μ).symm
  obtain ⟨_, -, _, _, _, h'⟩ := exists_def_of_on (A := A) C (by rw [← Pt.centre_map x' π, e, Pt.centre_map]; exact h.seed)
    (h.top.imp fun x₀ k => ⟨k.1, fun μ => by simpa using (maximalIdeal R).sub_mem (k.2 μ) (le_maximalIdeal ne (ex μ))⟩) on
  obtain ⟨γ, h, h'⟩ := h.common h'
  obtain ⟨w, hw⟩ := exists_sides S
  obtain ⟨_, k, N, -⟩ := h.exists_normal hw
  obtain ⟨_, k', N', -⟩ := h'.exists_normal hw
  exact ⟨nr, Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ (IsNoetherian.noetherian _)
    (sheet_le P k k' on (le_maximalIdeal ne) ex ((k.map π fun _ => rfl).unique (e ▸ k'.map π fun _ => rfl) (N.map π) (N'.map π)) ha
      fun j => sub_left_injective (ea j)) (maximalIdeal_le_jacobson _)⟩

end ArtinAllFields.EisensteinLadder.FlagFilling
