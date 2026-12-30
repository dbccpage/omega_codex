import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.IntegralForm
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.DemushkinGroup
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Point
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing Function
open FlaggedLoci (𝔡)
open scoped Classical ArtinAllFields.EF.LocalAtP.Lo
variable {p n : ℕ} [Fact p.Prime] {O B R σ : Type} [CommRing O] [IsScal p O] [CommRing B] [IsCNL B] [Algebra O B] {D : Setting p} {S : D.K.Lev}
  {X : Set (WildPrime D.K)} {𝔭 𝔶 : Ideal (PlainUniversalRing O D Empty n)}

variable (D) in
abbrev ThinBaseRing : Type := {v : WildPrime D.K // base D v = v}
variable (n D) in
abbrev ThinEntryIndex : Type := ThinBaseRing D × Fin 3 × {e : Fin (n + 1) × Fin (n + 1) // e.1 ≤ e.2}

theorem ThinBaseRing.up (v : ThinBaseRing D) : up v.1.1 = true := v.2 ▸ Lo.up_base v.1
theorem four_le (v : WildPrime D.K) : 4 ≤ v.1.place.locDeg D.K.G :=
  le_trans (by have := Nat.one_le_pow 4 (3 * D.N) (show 0 < 3 * (2 * D.b + 1) by omega); omega) (D.le_locDeg D.L_le_K D.K_le_F v.2)

def sig (v : D.K.Prime) : Dec v →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (D.K.σ g)) fun _ _ => (Fld.Lev.σ_mem (S := wildLev D.K)).1 _ _

variable (O) in
def entry (g : ∀ v : ThinBaseRing D, Fin 3 → Dec v.1.1) (e : ThinEntryIndex n D) : PlainLocalUniversalRing O D Empty n := (((uQ O D Empty n).c e.1.1 (g e.1 e.2.1)).y - 1) e.2.2.1.1 e.2.2.1.2

theorem exists_tangent_vectors_dual_entries [IsDomain B] (f : PlainLocalUniversalRing O D Empty n →ₐ[O] B) [IsLocalHom f] (l : conditionLocalIdeal₂ O n (𝔡 D.K) ≤ RingHom.ker f) (g : ∀ v : WildPrime D.K, Fin 4 → Dec v.1)
    (dual : ∀ v a, ∃ z ∈ homs p _, z (g v a) = 1 ∧ ∀ b ≠ a, z (g v b) = 0) (inj : ∀ v : ThinBaseRing D, Injective fun i => f (((uQ O D Empty n).c v (g v 3)).y i i)) :
    (p : B) = 0 ∧ (uQ O D Empty n).Avoids O 1 (RingHom.ker f) ∧ ∃ g' : ∀ v : ThinBaseRing D, Fin 3 → Dec v.1.1, (∀ v a, Abelianization.of (g' v a) = .of (g v a.castSucc)) ∧
      ∀ e, ∃ d ∈ Tan f (conditionLocalIdeal₂ O n ({} : Cond D.K)), d (entry O g' e) ≠ 0 ∧ ∀ e' ≠ e, d (entry O g' e') = 0 := by
  obtain ⟨δ, H⟩ := exists_diag l
  have dg (v g i) : f (((uQ O D Empty n).c v g).y i i) = δ v i g := by simpa using congrFun₂ (H.y v g) i i
  simp only [dg] at inj
  choose g' ab Z using fun v : ThinBaseRing D => exists_entries H.p_eq v.1.2 (four_le v.1) (g v ·.castSucc)
    (fun a => (dual v a.castSucc).imp fun z h => ⟨h.1, h.2.1, fun b n => h.2.2 _ (by simpa)⟩) (δ v) (H.cont v) (H.res v.1) (inj v)
  refine ⟨H.p_eq, H.avoids fun v b => ⟨_, inj ⟨v, b⟩⟩, g', ab, ?_⟩
  rintro ⟨v, a, ⟨i, k⟩, le⟩
  obtain ⟨z, c, mul, t, ne, o⟩ := Z v a i k
  obtain ⟨y, y1, y0⟩ : ∃ y : ∀ u : WildPrime D.K, Dec u.1 → B, y v = z ∧ ∀ u ≠ v.1, y u = 0 := ⟨Pi.single v.1 z, by simp, fun u n => by simp [n]⟩
  obtain ⟨d, hd, e⟩ := H.tan (fun u g => .of fun i' k' => if i' = i ∧ k' = k then y u g else 0) fun u i' k' => by
    obtain rfl | q := eq_or_ne u v.1
    swap; · simp [y0 u q, IsCont.const]
    by_cases q : i' = i ∧ k' = k
    swap; · simp [q, IsCont.const]
    simp only [Matrix.of_apply, q, and_self, if_true, y1]
    exact ⟨c, mul, t, by simp [Out, v.up, show ¬ k < i from le.not_gt]⟩
  have val (x : ThinEntryIndex n D) : d (entry O g' x) = if x.2.2.1.1 = i ∧ x.2.2.1.2 = k then y x.1 (g' x.1 x.2.1) else 0 := by
    simp [entry, e _ x.1.2, Matrix.one_apply, apply_ite d, FlaggedLoci.tan_one hd]
  refine ⟨d, hd, by simpa [val, y1], ?_⟩
  rintro ⟨u, b, ⟨i', k'⟩, _⟩ n
  rw [val, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  obtain rfl | q := eq_or_ne u v
  · exact (congrFun y1 _).trans (o b (by simpa using n))
  · exact congrFun (y0 u (Subtype.coe_injective.ne q)) _

include p in
theorem exists_point {I 𝔶 : Ideal (Ser O σ)} (c : IsCNL (_ ⧸ I)) (l : I ≤ 𝔶) (q : 𝔶.IsPrime) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (_ : Algebra O B) (g : Ser O σ →ₐ[O] B), IsLocalHom g ∧ RingHom.ker g = 𝔶 ∧ Surjective g ∧
      ∀ {τ : Type} [Finite τ] (f : Ser O τ →ₐ[O] Ser O σ), SmoothAt (Algebra.ofId O _) ⊥ I 𝔶 →
        (∀ e, ∃ d ∈ Tan g I, d (f (Ser.X O e)) ≠ 0 ∧ ∀ e' ≠ e, d (f (Ser.X O e')) = 0) → SmoothAt f ⊥ I 𝔶 :=
  ⟨_ ⧸ 𝔶, inferInstance, inferInstance, Smo.isCompleteNoetherianLocal_quotient_of_le l le_rfl q, inferInstance, Ideal.Quotient.mkₐ O 𝔶, FlaggedLoci.local_mk _, Ideal.mk_ker,
    Ideal.Quotient.mk_surjective, fun f => smooth_of_dual f⟩

theorem core_le (U : Lo.IsUnobstructedBasePoint 𝔭 X S) : conditionSolutionIdeal O 0 D.F (𝔡 D.K) S ≤ 𝔭 ∧ (𝔡 D.K).ideal O (uP O D Empty n).toLoc ≤ 𝔭 := by
  have := U.core
  simp only [parallelDiagonalIdeal, conditionSolutionIdeal, sup_le_iff] at this ⊢
  exact ⟨this.1, this.1.2⟩

theorem exists_smooth (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (w : HasWitness 𝔭) : ∃ (𝔶 : _) (g : ∀ v : ThinBaseRing D, Fin 3 → Dec v.1.1) (f : Ser O (ThinEntryIndex n D) →ₐ[O] PlainUniversalRing O D Empty n),
    SmoothAt f ⊥ (conditionSolutionIdeal O 0 D.F {} S) 𝔶 ∧ parallelLocus 0 𝔭 {} S = sat (conditionSolutionIdeal O 0 D.F {} S) 𝔶 ∧ (p : PlainUniversalRing O D Empty n) ∈ 𝔶 ∧ (∀ v a, D.K.σ (g v a) = 0 ↔ a ≠ 0) ∧
      (∀ e, f (Ser.X O e) = plainLocalToUniversal O D Empty n (entry O g e)) ∧ ∀ e, f (Ser.X O e) ∈ 𝔶 := by
  choose γ w one using w
  choose g kill σ z hom z1 z0 using fun v : WildPrime D.K => exists_four D.f1 v.2 (four_le v) (γ v) (w v)
  obtain ⟨𝔶, q, l, le, H⟩ : ∃ 𝔶 : Ideal _, 𝔶.IsPrime ∧ conditionSolutionIdeal O 0 D.F (𝔡 D.K) S ≤ 𝔶 ∧ 𝔶 ≤ 𝔭 ∧ ∀ (v : ThinBaseRing D) h, γ v h = 1 → let y := ((uQ O D Empty n).c v h).y
      (z v 3 h = 0 → ∀ i k, plainLocalToUniversal O D Empty n ((y - 1) i k) ∈ 𝔶) ∧ (z v 3 h = 1 → ∀ i k, plainLocalToUniversal O D Empty n (y i i - y k k) ∈ 𝔶 → i = k) := by
    have s := U.rel (𝔠 := 𝔡 D.K) U.smooth.prime (core_le U).1 le_rfl
    obtain ⟨B, _, _, _, _, f, _, rfl, -⟩ := exists_point s.isCompleteNoetherianLocal_quotient₄ s.mem s.prime
    obtain ⟨δ, H⟩ := exists_diag (f := f.comp (plainLocalToUniversal O D Empty n)) fun r m => s.mem (s.le m)
    obtain ⟨𝔮, q, a, b, c⟩ := H.twist fun v => toHom (hom v 3)
    obtain ⟨𝔶, pr, l, le, rfl⟩ := s.goingDown q a b
    refine ⟨𝔶, pr, l, le, fun v h k => c v v.2 h fun i => ?_⟩
    rw [← H.chr, ← map_one f, ← (RingHom.sub_mem_ker_iff f).1 (one v h i k)]
    rw [← Lo.map_plainLocalToUniversal]; rfl
  have ld : conditionSolutionIdeal O 0 D.F (.diag {}) S ≤ 𝔶 := le_trans (sup_le_sup_left (cut_le (𝔠 := 𝔡 D.K) fun _ => subset_rfl) _) l
  have s := U.rel q (Lo.pall_le_pall_diag.trans ld) le
  obtain ⟨B, _, _, _, _, f, _, rfl, -, test⟩ := exists_point s.isCompleteNoetherianLocal_quotient₄ s.mem q
  obtain ⟨hp, av, g', ab, T⟩ := exists_tangent_vectors_dual_entries (f.comp (plainLocalToUniversal O D Empty n)) (fun r m => l ((U.rel q l le).le m)) g (fun v a => ⟨_, hom v a, z1 v a, z0 v a⟩)
    fun v i k e => (H v _ (kill v 3)).2 (z1 v 3) i k ((RingHom.sub_mem_ker_iff (f.comp (plainLocalToUniversal O D Empty n))).2 e)
  replace av := (Lo.avoids_comap Lo.map_plainLocalToUniversal (𝔭 := RingHom.ker f)).1 av
  have m (e : ThinEntryIndex n D) : plainLocalToUniversal O D Empty n (entry O g' e) ∈ RingHom.ker f :=
    (H e.1 _ ((ab_eq (γ e.1).toMonoidHom (ab e.1 e.2.1)).trans (kill _ _))).1
      ((ab_eq (toHom (hom e.1 3)).toMonoidHom (ab e.1 e.2.1)).trans (z0 e.1 3 _ (Fin.castSucc_ne_last _))) _ _
  obtain ⟨F, hF⟩ := AnalyticLocalRing.ex (O := O) _ fun e => le_maximalIdeal q.ne_top (m e)
  have abs := U.abs par_free q s.mem le av
  rw [FlaggedLoci.coef_neg id] at abs
  refine ⟨_, g', F, test F abs fun e => ?_, U.locus_eq par_free q ld le av, by simpa using hp, fun v a => ?_, hF, fun e => by rw [hF]; exact m e⟩
  · obtain ⟨d, hd, ne, o⟩ := T e
    obtain ⟨u, hu, L⟩ := s.exists_tan
    obtain ⟨d', hd', x⟩ := L f s.mem d hd
    exact ⟨d', hd', by rw [hF, x]; exact mul_ne_zero hu ne, fun e' n => by rw [hF, x, o e' n, mul_zero]⟩
  · rw [show D.K.σ (g' v a) = D.K.σ (g v a.castSucc) from ab_eq (sig _) (ab v a), σ]; simp

theorem Good.thin {P : Pl D Empty n B} (h : Good S P) (H : ∀ v : ThinBaseRing D, ∃ g : Fin 3 → Dec v.1.1, (∀ a, D.K.σ (g a) = 0 ↔ a ≠ 0) ∧
    (P.c v (g 0)).y ∈ Submonoid.closure {(P.c v (g 1)).y, (P.c v (g 2)).y}) (w) (m : w ∈ pPlaces p) : ∃ g : D.K.G, ↑g ∈ w.D ∧ D.K.σ g ≠ 0 ∧ P.r g = 1 := by
  obtain ⟨v, γ, mγ, rfl⟩ : ∃ v : ThinBaseRing D, ∃ γ ∈ D.F, γ • v.1.1.place = w := by
    obtain ⟨v, γ, m, e⟩ := exists_wp D m
    exact ⟨⟨_, Lo.base_base v⟩, γ * carry D v, mul_mem (D.K_le_F m) (Lo.carry_spec v).1, by rw [mul_smul, (Lo.carry_spec v).2, e]⟩
  obtain ⟨g, σ, o⟩ : ∃ g : Dec v.1.1, sig _ g ≠ 1 ∧ (P.c v g).y = 1 := by
    obtain ⟨g, σ, m⟩ := H v
    let c : Dec v.1.1 →* Mat n B := ⟨⟨fun g => (P.c v g).y, h.pl.c_one v⟩, fun a b => (h.pl.c_mul v a b).trans (by rw [dmul_zero_exp_eq_omul, triangularAlgebraMul_eq_mul_of_triangular _ (h.tri v a) (h.tri v b)])⟩
    obtain ⟨k, (s : sig _ k = 1), (e : c k = c (g 0))⟩ := (Submonoid.closure_le (S := (MonoidHom.mker (sig _)).map c)).2
      (Set.pair_subset ⟨g 1, (σ 1).2 (by decide), rfl⟩ ⟨g 2, (σ 2).2 (by decide), rfl⟩) m
    exact ⟨k⁻¹ * g 0, by rw [map_mul, map_inv, s, inv_one, one_mul]; exact fun z => (σ 0).1 z rfl,
      show c _ = 1 by rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]⟩
  have r : P.r g.1 = 1 := by
    obtain ⟨z, e⟩ := (isAssociativeExponents_zero.units h.small).j v.1
    rw [dmul_zero_exp_eq_omul] at e
    simpa [Pl.mul, dmul_zero_exp_eq_omul, o, orderMul_assoc, e] using congrArg (triangularAlgebraMul P.t · z) (h.pl.frame v g)
  have mg := D.K_le_F g.1.2
  have mK : γ * g.1.1 * γ⁻¹ ∈ D.K.G := D.L_le_K (D.galois_L.conj_mem γ mγ _ (D.split v.1.2 ⟨g.2, mg⟩))
  refine ⟨⟨_, mK⟩, Place.mem_D_smul.2 (by simpa [mul_assoc] using show g.1.1 ∈ v.1.1.place.D from g.2), ?_, ?_⟩
  · rw [Fld.σ, Fld.dε, show D.K.ε ⟨_, mK⟩ = D.K.ε g by simp [Fld.ε]]; exact σ
  · have e := h.pl.mul _ mg _ (inv_mem mγ)
    rw [r, Pl.mul, isAssociativeExponents_zero.one_mul, star_of_mem (D.K.le g.1.2)] at e
    rw [Subgroup.coe_mk, mul_assoc, h.pl.mul _ mγ _ (mul_mem mg (inv_mem mγ)), e, ← h.pl.mul _ mγ _ (inv_mem mγ), h.pl.junk _ (by simp)]

theorem dense (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (w : HasWitness 𝔭) [IsDomain B] {π : PlainUniversalRing O D Empty n →ₐ[O] B} (su : Surjective π) (k : RingHom.ker π = parallelLocus 0 𝔭 {} S) {b : B}
    (h : ∀ (𝔞 : Ideal B) (e : ℕ), maximalIdeal B ^ e ≤ 𝔞 →
      (∀ w ∈ pPlaces p, ∃ g : D.K.G, ↑g ∈ w.D ∧ D.K.σ g ≠ 0 ∧ ∀ i k, π (Ser.X O (.inr (.inr (g.1, i, k)))) ∈ 𝔞) → b ∈ 𝔞) : b = 0 := by
  obtain ⟨𝔶, g, f, s, e, hp, σ, x, m⟩ := exists_smooth U w
  rw [e] at k
  have := local_onto su
  have G := (good_iff π).1 ((le_sat s.prime).trans k.ge)
  obtain ⟨𝔮, _, rfl⟩ : ∃ 𝔮 : Ideal B, 𝔮.IsPrime ∧ 𝔮.comap π.toRingHom = 𝔶 :=
    have := s.prime
    have l := k.trans_le (sat_le this s.mem le_rfl)
    ⟨_, Ideal.map_isPrime_of_surjective su l, (Ideal.comap_map_of_surjective' π su _).trans (sup_eq_left.2 l)⟩
  refine words (g := π.toRingHom) su k s (by simpa using hp) m (fun v a => (((uP O D Empty n).map π).c v (g v a)).y) (fun v a i k => ?_) fun 𝔞 e l W => ?_
  · split_ifs with le
    · have y (h) : plainLocalToUniversal O D Empty n (((uQ O D Empty n).c v h).y i k) = ((uP O D Empty n).c v h).y i k := by rw [← Lo.map_plainLocalToUniversal]; rfl
      simp [x, entry, y, Matrix.one_apply]
    · rw [Matrix.sub_apply, G.tri v _ i k (by simpa [Out, v.up] using le), Matrix.one_apply_ne (le ·.le), sub_self]
  obtain rfl | ne := eq_or_ne 𝔞 ⊤
  · exact Submodule.mem_top
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := 𝔞))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔞))
  refine h 𝔞 e l fun w m => ((G.map (Ideal.Quotient.mk 𝔞)).thin (fun v => ⟨g v, σ v, W v⟩) w m).imp fun g ⟨a, b, c⟩ => ⟨a, b, fun i k => ?_⟩
  rw [← co_uP]; exact near_iff.2 c i k

variable [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {P : Pl D Empty n R} {Z : MC.Rep p n R}

theorem local_emb {π : PlainUniversalRing O D Empty n →ₐ[O] B} [IsLocalHom π] (z : IsZForm S (RingHom.ker π) P Z) :
    ∃ φ : R →+* B, Injective φ ∧ IsLocalHom φ ∧ ∀ c, φ (P.co c) = π (Ser.X O c) := by
  obtain ⟨φ, inj, x⟩ : ∃ φ : R →+* B, Injective φ ∧ ∀ c, φ (P.co c) = π (Ser.X O c) := by
    obtain ⟨φ, inj, e⟩ := z.emb
    refine ⟨(Ideal.kerLiftAlg π).toRingHom.comp φ, (Ideal.kerLiftAlg_injective π).comp inj, fun c => ?_⟩
    rw [RingHom.comp_apply, ← Pl.co_map φ, e, Pl.co_map, uP, Pl.co_of]; rfl
  have := local_alg π
  have := complete (p := p) (algebraMap O B)
  let := (φ.comp (algebraMap ℤ_[p] R)).toAlgebra
  have l := isLocalHom_of_padicInt (algebraMap ℤ_[p] B)
  have : IsLocalHom (algebraMap ℤ_[p] R) := ⟨fun a u => l.1 a (u.map φ)⟩
  have l := (Ser.isLocalHom_iff (AlgHom.comp ⟨φ, fun _ => rfl⟩ (P.hom ℤ_[p]))).2 fun c => by
    rw [AlgHom.comp_apply, Pl.hom, Ser.ev_X z.small]; exact Set.mem_of_eq_of_mem (x c) (Cut.X_mem π c)
  exact ⟨φ, inj, ⟨z.onto.forall.2 fun a u => (l.1 a u).map _⟩, x⟩

theorem isLocus (U : Lo.IsUnobstructedBasePoint 𝔭 X S) : IsLocus 𝔭 {} S (parallelLocus 0 𝔭 {} S) :=
  U.isLocus par_free ((cut_le (𝔠 := 𝔡 D.K) fun _ => Set.empty_subset _).trans (core_le U).2)

theorem eq_zero_of_forall_thin_mem (U : Lo.IsUnobstructedBasePoint 𝔭 X S) (w : HasWitness 𝔭) (z : IsZForm S (parallelLocus 0 𝔭 {} S) P Z) (r : R)
    (h : ∀ 𝔞 (e : ℕ), maximalIdeal R ^ e ≤ 𝔞 → Thin Z 𝔞 D.K → r ∈ 𝔞) : r = 0 := by
  obtain ⟨q, l⟩ := (isLocus U).min.1
  obtain ⟨B, _, _, _, _, π, _, k, su, -⟩ := exists_point U.smooth.isCompleteNoetherianLocal_quotient₄ (plainSolutionIdeal_le_pall.trans l) q
  rw [← k] at z
  obtain ⟨φ, inj, _, x⟩ := local_emb z
  refine (map_eq_zero_iff φ inj).1 (dense U w su k fun 𝔞 e l T => h (𝔞.comap φ) e ?_ fun w m => (T w m).imp fun g ⟨a, b, c⟩ => ⟨a, b, fun i k => ?_⟩)
  · exact (Ideal.pow_right_mono (J := (maximalIdeal B).comap φ) (map_nonunit φ) e).trans ((Ideal.le_comap_pow φ e).trans (Ideal.comap_mono l))
  · have := c i k
    rw [← x] at this; rw [z.x]; exact this

end ArtinAllFields.EF.MC.ThinLocus
