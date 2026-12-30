import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.Main
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.SummandMaps
noncomputable section
namespace ArtinAllFields.EF.Rat.Two.TwoFlagJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing Function
open scoped Classical Matrix
open RingHom (ker)
variable {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {V : ℕ → Ideal (𝔹 O D)}

theorem inc_w : inc O D n (plainDataHom O D n (uT O D.K n).w) = (uP O D Unit n).w :=
  congrArg (·.w) ((TripodSolutions.FigureSolutions.uT_map_comp_dataP (inc O D n)).trans (congrArg (·.dat) (comp_inc (.id O (PlainUniversalRing O D Unit n)))))
theorem map_inc : (uP O D Empty n).map (inc O D n) = bare (uP O D Unit n) := comp_inc (.id O (PlainUniversalRing O D Unit n))
theorem map_turn₂ : (uP O D Empty n).map (zetaTurnAlgHom O D n) = (uP O D Unit n).turn (zeta O D n) := map_comp_trn_eq_turn (.id O (PlainUniversalRing O D Unit n))

theorem turn_dataP (r) : zetaTurnAlgHom O D n (plainDataHom O D n r) = inc O D n (plainDataHom O D n (swapParameters O D n r)) := by
  have k (f : 𝕋 O D.K n →ₐ[O] PlainUniversalRing O D Unit n) : (uT O D.K n).map (f.comp (swapParameters O D n)) = { (uT O D.K n).map f with toPar := ((uT O D.K n).map f).toPar.swap D } :=
    congrArg (Dat.map f) (universalHeckeData_map_swap (O := O) (D := D) (n := n))
  refine AlgHom.congr_fun (ArtinAllFieldsProofs.FrameExchangeSubstitution.dat_ext_hom (D := D) (f := (zetaTurnAlgHom O D n).comp (plainDataHom O D n)) (g := ((inc O D n).comp (plainDataHom O D n)).comp (swapParameters O D n)) ?_) r
  rw [k, TripodSolutions.FigureSolutions.uT_map_comp_dataP, TripodSolutions.FigureSolutions.uT_map_comp_dataP, map_inc, map_turn₂]
  generalize zeta O D n = ζ; generalize uP O D Unit n = P
  rfl

def flip (P : Pl D Empty n B) : Pl D Empty n B := { P with toPar := P.toPar.swap D, x := fun g => ⟨(P.x g).y, 0⟩ }
theorem flip_mem {P : Pl D Empty n B} {I : Ideal B} (h : ∀ a, P.co a ∈ I) (a) : (flip P).co a ∈ I := by
  have k := h a
  rcases a with (((_ | ⟨v, g, i⟩) | _ | _) | ⟨_, _ | _⟩ | _ | _) | _
  exacts [k, h (.inl (.loc (.par (.δ v g _)))), k, k, k, zero_mem _, k, k, k]
theorem flip_map {C : Type} [CommRing C] (f : B →+* C) (P : Pl D Empty n B) : (flip P).map f = flip (P.map f) :=
  Pl.ext rfl rfl rfl rfl (funext fun _ => El.ext rfl (funext fun _ => map_zero f)) rfl rfl rfl rfl
theorem flip_turn (P : Pl D Unit (n + n + 1) B) (ζ) : CompressionFaces.bare (flip (P.turn ζ)) = CompressionFaces.bare (bare P) := by
  refine Pl.ext rfl (funext₃ fun v g i => congrArg (P.δ v g) ?_) rfl rfl rfl rfl rfl rfl rfl
  split_ifs; swap; rfl
  refine Fin.ext ?_
  simp only [sh, Fin.val_ofNat, Nat.add_mod_mod, id]
  rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega

theorem exists_free (r) : ∃ r', CompressionFaces.forgetFrame O D _ r' = r' ∧ zetaTurnAlgHom O D (n + n + 1) r' = inc O D _ (CompressionFaces.forgetFrame O D _ r) := by
  obtain ⟨σ, h⟩ : ∃ σ : _ →ₐ[O] _, (uP O D Empty (n + n + 1)).map σ = flip (uP O D Empty _) := ⟨_, Pl.map_hom (flip_mem Pl.uP_mem')⟩
  refine ⟨σ (CompressionFaces.forgetFrame O D _ r), AlgHom.congr_fun (CompressionFaces.algHom_ext_of_map_universal (f := ((CompressionFaces.forgetFrame O D _).comp σ).comp (CompressionFaces.forgetFrame O D _)) (g := σ.comp (CompressionFaces.forgetFrame O D _)) ?_) r,
    AlgHom.congr_fun (CompressionFaces.algHom_ext_of_map_universal (f := ((zetaTurnAlgHom O D _).comp σ).comp (CompressionFaces.forgetFrame O D _)) (g := (inc O D _).comp (CompressionFaces.forgetFrame O D _)) ?_) r⟩ <;>
    rw [CompressionFaces.forgetFrame_map, CompressionFaces.forgetFrame_map, TripodSolutions.FigureSolutions.map_comp, h, flip_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · rw [CompressionFaces.map_forgetFrame]; rfl
  · rw [map_turn₂, map_inc, flip_turn]

theorem tied_le (P : Loc D.K m B) : (tied D b).ideal O P ≤ (Bases.zCond D 0 n b).ideal O P := Ideal.span_mono fun r e => by
  induction e with
  | w => exact .w
  | tri v g i k o => exact .tri v g i k o
  | chr v g i => exact .chr v g i
  | tors v g j t => exact .tors v g j t
  | wt v g i h a I => exact .wt v g i h a I
  | cut v g i k a => exact .cut v g i k a
  | half v g i k a c => exact .half v g i k (.inl a) c
  | tie v g i k a => exact .tie v g i k (.inl a)
  | zero _ a | modp _ a => exact a.elim

theorem high_tied {A : D.Cls} (B : Bases O A) (s : IsSeg D 0 n b) : ∀ᶠ S in high A, conditionSolutionIdeal O 0 D.K.G (tied D b) S ≤ (B.Z 0 n b S).comap (toK O D Empty _) := by
  filter_upwards [(LocalAtP.Lo.eventually_far_un (B.isBase 0 (n + n + 1))).filter_mono high_le] with S P
  have L : IsLocus _ _ S (B.Z 0 n b S) := P.isLocus (LocalAtP.Lo.par_z (a := 0) s.le) (LocalAtP.Lo.z_core.trans P.core)
  exact le_trans (sup_le_sup_left (tied_le _) _) (JetLifting.pall_le_comap_toK L.min.1.2)

theorem comap_put_inc_and_trn_eq_self {𝔷 : Ideal (PlainUniversalRingEmpty O D (n + n + 1))} (pa : conditionSolutionIdeal O 0 D.K.G (tied D b) S ≤ 𝔷) :
    (𝔷.comap (put O D _ 0)).comap (inc O D _) = 𝔷 ∧ (𝔷.comap (put O D _ 0)).comap (zetaTurnAlgHom O D _) = 𝔷 := by
  obtain ⟨B, _, _, z, rfl, -⟩ := exists_ker (O := O) 𝔷
  have ez := map_comp_put_eq_withL (zero_mem _) z; have be := bare_eq (le_sup_left.trans pa)
  have ζ : z.comp (put O D _ 0) (zeta O D _) = 0 := (congrArg (·.l ()) ez).trans (map_zero z)
  have k (g : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] _) (h : (uP O D Empty _).map ((z.comp (put O D _ 0)).comp g) = (uP O D Empty _).map z) : ((ker z).comap (put O D _ 0)).comap g = ker z :=
    congrArg RingHom.ker (comp_ext_of_map_universal z ((put O D _ 0).comp g) (.id O _) h)
  exact ⟨k _ (by rw [comp_inc, ez]; exact be), k _ (by rw [map_comp_trn_eq_turn, ez, ζ]; exact turn_tied be ((cond_le z).1 (le_sup_right.trans pa)))⟩

theorem mem_two {r} : r ∈ turnPairClosureIdeal V S m n b ↔ ∃ e : ℕ, ess O D _ ^ e * r ∈ both n b m S V := by rw [both, inc, zetaTurnAlgHom]; exact mem_div
theorem onC_le : onC V S m _ b ≤ (turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _).comap (inc O D _) ∧ onC V S m _ (n + 1 + b) ≤ (turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _).comap (zetaTurnAlgHom O D _) := by
  rw [← Ideal.map_le_iff_le_comap, ← Ideal.map_le_iff_le_comap, ← sup_le_iff]
  exact le_sup_of_le_left fun r h => mem_two.2 ⟨0, Ideal.mul_mem_left _ _ h⟩

theorem shape {f : PlainUniversalRing O D Unit (n + n + 1) →ₐ[O] B} (l : turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _ ≤ ker f) :
    (uP O D Unit _).map f = withParameter ((uP O D Empty _).map (f.comp (inc O D _))) (f (zeta O D _)) := by
  have x := bare_eq (S := S) (f := f.comp (zetaTurnAlgHom O D _)) fun _ h => l (onC_le.2 (Ideal.mem_sup_left (Ideal.mem_sup_left h)))
  have c := (cent_le_ker_iff f).1 (le_sup_right.trans l)
  rw [map_comp_trn_eq_turn] at x; rw [comp_inc, show f (zeta O D _) = ((uP O D Unit _).map f).l () from rfl]
  generalize (uP O D Unit _).map f = P at x c
  exact Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (c.2 v g)) (congrArg (·.x) x.symm) rfl (funext fun v => El.ext rfl (c.1 v)) rfl rfl

theorem noeth {K} (l : turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _ ≤ K) : IsNoetherianRing (_ ⧸ K) := by
  by_cases ne : K = ⊤
  · have := Ideal.Quotient.subsingleton_iff.2 ne; exact isNoetherian_of_subsingleton ..
  obtain ⟨B, _, _, f, k, -⟩ := exists_ker (O := O) K
  have e := shape (l.trans k.ge)
  obtain ⟨C, _, _, π, su, kπ⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (π : PlainUniversalRingEmpty O D (n + n + 1) →+* C), Surjective π ∧ ker π = plainSolutionIdeal O 0 D.K.G S :=
    ⟨_, _, RealPair.std_zero_K_G.isCNL_quotient_plainSolutionIdeal₂, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  refine noeth_of π su (inc O D _) ne (fun _ h => l (onC_le.1 (Ideal.mem_sup_left (Ideal.mem_sup_left (kπ.le h))))) (zeta O D _) fun i => ?_
  have : f (Ser.X O i) = ((uP O D Unit _).map f).co i := by rw [Pl.co_map, uP, Pl.co_of]
  simp only [← k, RingHom.mem_ker, map_sub, sub_eq_zero, this, e]
  obtain a | _ | a := i
  exacts [.inr ⟨_, Pl.co_map (f.comp (inc O D _)) (uP O D Empty _) (.inl a)⟩, .inl rfl, .inr ⟨_, Pl.co_map (f.comp (inc O D _)) (uP O D Empty _) (.inr (.inr a))⟩]

variable (V S m n b) in
theorem exists_retract : ∃ ρ : _ →ₐ[O] _, ρ.comp (inc O D _) = inc O D _ ∧ ρ.comp (zetaTurnAlgHom O D _) = zetaTurnAlgHom O D _ ∧ ρ (zeta O D _) = zeta O D _ ∧
    turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _ ≤ (turnPairClosureIdeal V S m n b).comap ρ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₐ[O] _, (uP O D Unit (n + n + 1)).map ρ = forgetCentre (uP O D Unit _) := ⟨_, Pl.map_hom fun a => forgetCentre_mem a (Pl.uP_mem' a)⟩
  have ζ : ρ (zeta O D _) = zeta O D _ := congrArg (·.l ()) hρ
  have e₁ : ρ.comp (inc O D _) = inc O D _ := CompressionFaces.algHom_ext_of_map_universal (by rw [comp_inc, map_inc, hρ]; rfl)
  have e₂ : ρ.comp (zetaTurnAlgHom O D _) = zetaTurnAlgHom O D _ := CompressionFaces.algHom_ext_of_map_universal (by rw [map_comp_trn_eq_turn, map_turn₂, ζ, hρ]; rfl)
  refine ⟨ρ, e₁, e₂, ζ, fun r h => mem_two.2 ((mem_sup_centralCoordinateIdeal_iff.1 h).imp fun e h => ?_)⟩
  have h := Ideal.mem_map_of_mem ρ h
  rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker ρ).2 ((cent_le_ker_iff ρ).2 (by rw [hρ]; exact ⟨fun _ => rfl, fun _ _ => rfl⟩)), sup_bot_eq, both, Ideal.map_sup,
    Ideal.map_mapₐ, Ideal.map_mapₐ, e₁, e₂, map_mul, map_pow, map_ess, hρ] at h
  exact h

variable {E : LocalAtP.Scal O} {R : ArtinLocalAlgebra E.κ}
theorem unit_iff (x : Tay E B R) {r} : IsUnit (x.f r) ↔ x.pt r ≠ 0 := by
  have := IsLocalHom.of_surjective R.r.toRingHom fun a => ⟨_, R.r.commutes a⟩
  rw [← isUnit_map_iff R.r.toRingHom]; simp [x.res]

theorem exists_jet (x : Tay E _ R) (nil : IsNilpotent (x.f (zeta O D _))) (l : turnPairClosureIdeal V S m n b ≤ x.ker) : ∃ f : PlainUniversalRing O D Unit (n + n + 1) →ₐ[O] R, turnPairClosureIdeal V S m n b ⊔ centralCoordinateIdeal O D _ ≤ ker f ∧
    (∀ r, x.f (inc O D _ r) = f (inc O D _ r)) ∧ (∀ r, x.f (zetaTurnAlgHom O D _ r) = f (zetaTurnAlgHom O D _ r)) ∧ ∀ u, x.pt.comp (inc O D _) (put O D _ 0 u) ≠ 0 → IsUnit (f u) := by
  obtain ⟨ρ, e₁, e₂, ζ, le⟩ := exists_retract n b m S V
  have zero {r} (h : IsNilpotent (x.f r)) : x.pt r = 0 := not_not.1 ((unit_iff x).not.1 h.not_isUnit)
  refine ⟨x.f.comp ρ, fun _ h => l (le h), fun r => congrArg x.f (AlgHom.congr_fun e₁.symm r), fun r => congrArg x.f (AlgHom.congr_fun e₂.symm r),
    fun u h => (unit_iff (x.comp ρ)).2 ?_⟩
  have s := shape (f := x.pt.comp ρ) fun r h => zero (r := ρ r) ⟨1, (pow_one _).trans (l (le h))⟩
  have := comp_ext_of_map_universal (x.pt.comp ρ) ((inc O D _).comp (put O D _ 0)) (.id O _) (by
    rw [← AlgHom.comp_assoc, map_comp_put_eq_withL (zero_mem _), AlgHom.comp_id, s, map_zero, AlgHom.comp_apply, ζ, zero nil])
  rw [← e₁] at h
  exact (AlgHom.congr_fun this u).symm.trans_ne h

end ArtinAllFields.EF.Rat.Two.TwoFlagJets
