import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolution.TwistedKernel
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolution.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.InvariantSetLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.LocalLifts
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroCorrection
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction ArtinAllFieldsProofs.LiftOfKilledObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem gmul_conj_eq_one_add_orderPolyShift {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (η : Fin (m + 1) → R) (A B G H : El m R) (hab : groupLaw₂ t A B = 1)
    (hba : groupLaw₂ t B A = 1) (hg : G.y = 1 + orderPolyShift t η H.y) :
    (groupLaw₂ t A (groupLaw₂ t G B)).y = 1 + orderPolyShift t η (groupLaw₂ t A (groupLaw₂ t H B)).y := by
  have e1 : triangularAlgebraMul t A.y B.y = 1 := (groupMul_y_eq_algebraMul t A B).symm.trans (congrArg El.y hab)
  have e2 : triangularAlgebraMul t B.y A.y = 1 := (groupMul_y_eq_algebraMul t B A).symm.trans (congrArg El.y hba)
  rw [groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, ← orderMul_assoc, ← orderMul_assoc]
  exact chart_conj η e1 e2 hg

set_option maxHeartbeats 1000000 in
theorem correct_core {R₀ : Type} [CommRing R₀] [IsCNL R₀] (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) (X : D.K.G →* MatrixVectorAlgebra n R₀) (l₀ : R₀)
    (lam₀ : 𝒰 O D.K n) (hφ : φ l₀ = Ideal.Quotient.mk 𝔶 lam₀)
    (hX : ∀ g, (X g).map φ = MatrixVectorAlgebra.mk ((xbar 𝔶).x g).y fun j => ((xbar 𝔶).x g).e j * tail j ((xbar 𝔶).x g⁻¹).y)
    (S₀ S : D.K.Lev) (hS₀ : core O n D S₀ ≤ 𝔶)
    (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C) [IsLocalHom g]
    (hN : N * N = ⊥) (h𝔶 : ∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) (hI : ∀ r ∈ sols O n S, g r ∈ N)
    (hl' : ∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0)
    [Module R₀ N] (hact : ∀ (r : R₀) (u : 𝒰 O D.K n) (z : N), φ r = Ideal.Quotient.mk 𝔶 u → ((r • z : N) : C) = g u * z)
    (x₀ : D.K.G → El n C) (hlc : IsLocallyConstant x₀) (h1 : x₀ 1 = 1)
    (hinv : ∀ a, ∀ j ∈ inertiaOff D.K.G S.set, x₀ (a * j) = x₀ a)
    (hmod : ∀ a, (x₀ a).map (Ideal.Quotient.mk N) = (((uS O D.K n).map g).x a).map (Ideal.Quotient.mk N))
    (N₀ : Submodule R₀ N) (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀))
    (hc : ∀ a b, groupLaw₂ ((uS O D.K n).map g).t (x₀ a) (x₀ b) = groupLaw₂ ((uS O D.K n).map g).t (1 + ι₀ N N₀ (c a b)) (x₀ (a * b)))
    {σ : Type} (v : σ → Place p) (hv : IsReps D.K.K S.set v) (hpl : ∀ i, (D.K.prime (v i)).place = v i)
    (y : σ → D.K.G → El n C)
    (s : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀))
    (hs : ∀ i a, ↑a ∈ (v i).D → x₀ a = groupLaw₂ ((uS O D.K n).map g).t (1 + ι₀ N N₀ (s i a)) (y i a))
    (hwild : ∀ i (hw : Wild (D.K.prime (v i))) (a : Dec (D.K.prime (v i))),
      groupLaw₂ ((uS O D.K n).map g).t (y i a) (((uS O D.K n).map g).j ⟨_, hw⟩) =
        groupLaw₂ ((uS O D.K n).map g).t (((uS O D.K n).map g).j ⟨_, hw⟩) (((uS O D.K n).map g).c ⟨_, hw⟩ a))
    (htame : ∀ i (hw : ¬ Wild (D.K.prime (v i))), ∃ η' : Fin (n + 1) → C,
      (∀ k, Ideal.Quotient.mk N (η' k) = Ideal.Quotient.mk N (((uS O D.K n).map g).η ⟨_, hw⟩ k)) ∧
      (y i (tau (D.K.prime (v i)))).y = 1 + orderPolyShift ((uS O D.K n).map g).t η' (y i (frob (D.K.prime (v i)))).y)
    (u : D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (hu : SmoothOn ⊤ u)
    (hunr : ∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u (a * j) = u a)
    (hdu : ∀ a b, l₀ ^ 6 • c a b = obstructionRep X N₀ a (u b) - u (a * b) + u a)
    (hcond : ∀ i, (fun a => l₀ ^ 6 • s i a) - u ∈ DiscreteCohomology.B1 (obstructionRep X N₀) (v i).D ∨
      (¬ Wild (D.K.prime (v i)) ∧ v i ∉ S₀.set ∧ (fun a => l₀ ^ 6 • s i a) - u ∈
        DiscreteCohomology.B1 (obstructionRep X N₀) (v i).D ⊔ (DiscreteCohomology.Z1 (obstructionRep X N₀) (v i).D ⊓
          (Submodule.span R₀ ((Set.range fun jm : Fin n × N₀ => MatrixVectorAlgebra.z jm.1 ⊗ₜ[R₀] jm.2) ∪
            Set.range fun am : ℕ × N₀ => ((X (frob (D.K.prime (v i))) - 1) ^ am.1) ⊗ₜ[R₀] am.2)).comap
          (LinearMap.proj (R := R₀) (φ := fun _ : D.K.G => (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (tau (D.K.prime (v i))))))) :
    ∃ P : Sol D.K n (TwistedSquareZeroRing N (g (lam₀ ^ 6))), IsSol S P ∧
      (∀ a, P.co (.loc a) = ιT N (g (lam₀ ^ 6)) (g (Ser.X O (SCo.loc a)))) ∧
      ∀ a, P.co a - ιT N (g (lam₀ ^ 6)) (g (Ser.X O a)) ∈ twKer N (g (lam₀ ^ 6)) := by
  set Pc := (uS O D.K n).map g with hPc
  set l := g (lam₀ ^ 6) with hldef
  set t := Pc.t with htdef
  set t' := ιT N l ∘ t with ht'
  have hne : N ≠ ⊤ := ArtinAllFieldsProofs.LiftOfKilledObstruction.ne_top N hN
  obtain ⟨hloc', hlochom⟩ := isLocalRing N l hne
  have : IsLocalHom (ιT N l) := hlochom
  have hl : ∀ z : N, ((l₀ ^ 6 • z : N) : C) = l * z := fun z => hact _ _ z (by rw [map_pow, map_pow, hφ])
  have hsm : ∀ r : R₀, ∃ c, ∀ z : N, ((r • z : N) : C) = c * z := fun r => by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (φ r)
    exact ⟨g w, fun z => hact r w z hw.symm⟩
  have ht : ∀ j, ∀ z ∈ N, t j * z = 0 := fun j => h𝔶 _ (hS₀ (t_mem_core S₀ j))
  have hres := resid_of_map_quotient_eq φ X hX S₀ hS₀ C N g hN h𝔶 hact x₀ hmod
  have htriv : ∀ a, x₀ a - 1 ∈ el (maximalIdeal C) := fun a =>
    res_triv_of_mod N hne _ _ (hmod a) (res_triv C g a)
  have conj (a : D.K.G) (m) : groupLaw₂ t' (OnePlusKernelElement N N₀ l (obstructionRep X N₀ a m)) ((x₀ a).map (ιT N l)) =
      groupLaw₂ t' ((x₀ a).map (ιT N l)) (OnePlusKernelElement N N₀ l m) :=
    conj_Em N N₀ l hN t ht X a _ (hres a) (tail_unit _ (htriv a)) (tail_unit_X X a) m
  let x' : D.K.G → El n (TwistedSquareZeroRing N l) := fun a => groupLaw₂ t' (OnePlusKernelElement N N₀ l (-u a)) ((x₀ a).map (ιT N l))
  have hm : ∀ a b, x' (a * b) = groupLaw₂ t' (x' a) (x' b) := fun a b => by
    have e1 : groupLaw₂ t' ((x₀ a).map (ιT N l)) ((x₀ b).map (ιT N l)) =
        groupLaw₂ t' (OnePlusKernelElement N N₀ l (l₀ ^ 6 • c a b)) ((x₀ (a * b)).map (ιT N l)) := by
      rw [← lift_Em N N₀ l (l₀ ^ 6) hl, ← map_groupMul, ← map_groupMul, hc]
    symm
    calc groupLaw₂ t' (x' a) (x' b)
        = groupLaw₂ t' (OnePlusKernelElement N N₀ l (-u a)) (groupLaw₂ t' (groupLaw₂ t' ((x₀ a).map (ιT N l)) (OnePlusKernelElement N N₀ l (-u b))) ((x₀ b).map (ιT N l))) := by
          simp only [x', groupMul_assoc]
      _ = groupLaw₂ t' (OnePlusKernelElement N N₀ l (-u a)) (groupLaw₂ t' (OnePlusKernelElement N N₀ l (obstructionRep X N₀ a (-u b)))
            (groupLaw₂ t' ((x₀ a).map (ιT N l)) ((x₀ b).map (ιT N l)))) := by rw [← conj a (-u b), groupMul_assoc]
      _ = x' (a * b) := by
          rw [e1, ← groupMul_assoc, ← groupMul_assoc, gmul_Em_eq_Em_add N N₀ l hN, gmul_Em_eq_Em_add N N₀ l hN]
          refine congrArg (fun m => groupLaw₂ t' (OnePlusKernelElement N N₀ l m) _) ?_
          rw [hdu, map_neg]; abel
  have hone : x' 1 = 1 := by
    have e : OnePlusKernelElement N N₀ l (l₀ ^ 6 • c 1 1) = 1 := by
      have := congrArg (El.map (ιT N l)) (hc 1 1)
      simpa [h1, map_groupMul, lift_Em N N₀ l (l₀ ^ 6) hl] using this.symm
    have e' : l₀ ^ 6 • c 1 1 = u 1 := by simp [hdu]
    show groupLaw₂ t' (OnePlusKernelElement N N₀ l (-u 1)) ((x₀ 1).map (ιT N l)) = 1
    rw [e'] at e
    have := Em_neg N N₀ l hN t (u 1)
    rw [e, groupMul_one] at this
    rw [h1, El.map_one, groupMul_one, this]
  have hulc : IsLocallyConstant u := by
    obtain ⟨U, hU⟩ := hu
    refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨(fun b : D.K.G => ((a⁻¹ * b : D.K.G) : 𝔾 p)) ⁻¹' (U : Set (𝔾 p)),
      U.toOpenSubgroup.isOpen'.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id)),
      by simpa using U.one_mem, fun b hb => ?_⟩
    simpa using hU a (a⁻¹ * b) trivial trivial hb
  have hhom : IsHom t' x' := ⟨hone, hm, fun a =>
    isCont_of_lc ((hulc.comp₂ hlc fun m x => groupLaw₂ t' (OnePlusKernelElement N N₀ l (-m)) (x.map (ιT N l))).comp a.val)⟩
  have hunr' : ∀ a ∈ inertiaOff D.K.G S.set, x' a = 1 := fun a ha => by
    have e1 : x₀ a = x₀ 1 := by simpa using hinv 1 a ha
    obtain ⟨w, hw, hwa⟩ := ha
    have e2 : u a = u 1 := by simpa using hunr w hw 1 a hwa
    show groupLaw₂ t' (OnePlusKernelElement N N₀ l (-u a)) ((x₀ a).map (ιT N l)) = 1
    rw [e1, e2]; exact hone
  have modEm (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) (G : El n (TwistedSquareZeroRing N l)) :
      (groupLaw₂ t' (OnePlusKernelElement N N₀ l m) G).map (Ideal.Quotient.mk (twKer N l)) = G.map (Ideal.Quotient.mk (twKer N l)) := by
    have gen : ∀ (R : Type) [CommRing R] (J : Ideal R) (r : Fin n → R) (A B : El n R), A.map (Ideal.Quotient.mk J) = 1 →
        (groupLaw₂ r A B).map (Ideal.Quotient.mk J) = B.map (Ideal.Quotient.mk J) := by
      intro R _ J r A B h
      rw [map_groupMul, h, one_groupMul]
    exact gen (TwistedSquareZeroRing N l) (twKer N l) t' (OnePlusKernelElement N N₀ l m) G (E_mod N l (κ N N₀ m))
  have hxK : ∀ a, (x' a).map (Ideal.Quotient.mk (twKer N l)) = ((Pc.x a).map (ιT N l)).map (Ideal.Quotient.mk (twKer N l)) :=
    fun a => (modEm _ _).trans (mod_of_mod N l (hmod a))
  have hD : ∀ i (a : D.K.G), a ∈ Dec (D.K.prime (v i)) → ↑a ∈ (v i).D := fun i a h =>
    (SetLike.ext_iff.1 (congrArg Place.D (hpl i)) _).1 h
  have hy : ∀ i a, ↑a ∈ (v i).D → (y i a).map (Ideal.Quotient.mk N) = (x₀ a).map (Ideal.Quotient.mk N) := fun i a ha => by
    have e1 : (1 + ι₀ N N₀ (s i a)).map (Ideal.Quotient.mk N) = 1 := by
      rw [← res_iff, add_sub_cancel_left]; exact ιN_mem N _
    rw [hs i a ha, map_groupMul, e1, one_groupMul]
  have conjy (i : σ) (a : D.K.G) (ha : ↑a ∈ (v i).D) (m) : groupLaw₂ t' (OnePlusKernelElement N N₀ l (obstructionRep X N₀ a m)) ((y i a).map (ιT N l)) =
      groupLaw₂ t' ((y i a).map (ιT N l)) (OnePlusKernelElement N N₀ l m) :=
    conj_Em N N₀ l hN t ht X a _ (resid_congr N hN _ _ _ (hy i a ha) (hres a))
      (tail_unit _ (res_triv_of_mod N hne _ _ (hy i a ha) (htriv a))) (tail_unit_X X a) m
  have key (i : σ) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) (z : D.K.G → MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) (a : D.K.G) (ha : ↑a ∈ (v i).D)
      (h : l₀ ^ 6 • s i a - u a = obstructionRep X N₀ a m - m + z a) :
      x' a = groupLaw₂ t' (OnePlusKernelElement N N₀ l (-m)) (groupLaw₂ t' (groupLaw₂ t' (OnePlusKernelElement N N₀ l (z a)) ((y i a).map (ιT N l))) (OnePlusKernelElement N N₀ l m)) := by
    have e : (x₀ a).map (ιT N l) = groupLaw₂ t' (OnePlusKernelElement N N₀ l (l₀ ^ 6 • s i a)) ((y i a).map (ιT N l)) := by
      rw [hs i a ha, map_groupMul, lift_Em N N₀ l (l₀ ^ 6) hl]
    show groupLaw₂ t' (OnePlusKernelElement N N₀ l (-u a)) ((x₀ a).map (ιT N l)) = _
    rw [e, ← groupMul_assoc, gmul_Em_eq_Em_add N N₀ l hN, groupMul_assoc t' (OnePlusKernelElement N N₀ l (z a)), ← conjy i a ha m, ← groupMul_assoc, ← groupMul_assoc,
      gmul_Em_eq_Em_add N N₀ l hN, gmul_Em_eq_Em_add N N₀ l hN]
    refine congrArg (fun m => groupLaw₂ t' (OnePlusKernelElement N N₀ l m) _) ?_
    rw [neg_add_eq_sub, h]; abel
  have chart (i : σ) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) (z : D.K.G → MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) (hw : ¬ Wild (D.K.prime (v i)))
      (h : ∀ a : D.K.G, ↑a ∈ (v i).D → l₀ ^ 6 • s i a - u a = obstructionRep X N₀ a m - m + z a) (η : Fin (n + 1) → TwistedSquareZeroRing N l)
      (hη : (groupLaw₂ t' (OnePlusKernelElement N N₀ l (z (tau (D.K.prime (v i))))) ((y i (tau (D.K.prime (v i)))).map (ιT N l))).y =
        1 + orderPolyShift t' η (groupLaw₂ t' (OnePlusKernelElement N N₀ l (z (frob (D.K.prime (v i))))) ((y i (frob (D.K.prime (v i)))).map (ιT N l))).y) :
      (x' (tau (D.K.prime (v i)))).y = 1 + orderPolyShift t' η (x' (frob (D.K.prime (v i)))).y := by
    rw [key i m z _ (hD i _ (tau_mem hw)) (h _ (hD i _ (tau_mem hw))),
      key i m z _ (hD i _ (frob_mem _)) (h _ (hD i _ (frob_mem _)))]
    exact gmul_conj_eq_one_add_orderPolyShift t' η _ _ _ _ (Em_neg N N₀ l hN t m) (mul_Em_neg N N₀ l hN t m) hη
  have hT : ∀ w : TamePrime D.K, ∃ η : Fin (n + 1) → TwistedSquareZeroRing N l,
      (x' (tau w.1)).y = 1 + orderPolyShift t' η (x' (frob w.1)).y ∧ (∀ k, η k - ιT N l (Pc.η w k) ∈ twKer N l) ∧
      (w.1 ∉ S.primes → η = 0) := by
    rintro ⟨w, hw⟩
    by_cases hS : w ∈ S.primes
    · obtain ⟨i, a, haK, e⟩ := hv.surj _ (S.mem_primes.1 hS)
      obtain rfl : D.K.prime (v i) = w := ((D.K.prime_eq_iff).2 ⟨a, haK, e⟩).symm.trans (D.K.prime_place w)
      obtain ⟨η', hη', hch⟩ := htame i hw
      have ch0 : ((y i (tau (D.K.prime (v i)))).map (ιT N l)).y =
          1 + orderPolyShift t' (ιT N l ∘ η') ((y i (frob (D.K.prime (v i)))).map (ιT N l)).y := by
        show (y i _).y.map (ιT N l) = _
        rw [hch, Matrix.map_add _ (map_add _), map_orderPolyShift, Matrix.map_one _ (map_zero _) (map_one _)]
        rfl
      have hη0 : ∀ k, ιT N l (η' k) - ιT N l (Pc.η ⟨_, hw⟩ k) ∈ twKer N l := fun k => ιT_sub_mem N l (hη' k)
      rcases hcond i with ⟨m, hm'⟩ | ⟨-, hS₀', hsup⟩
      · refine ⟨ιT N l ∘ η', chart i m 0 hw (fun a ha => by simpa using hm' a ha) _ ?_, hη0, fun h => absurd hS h⟩
        simpa [Em_zero] using ch0
      · obtain ⟨b, ⟨m, hm'⟩, z, hz, hbz⟩ := Submodule.mem_sup.1 hsup
        have hkill : ∀ k, ∀ x ∈ N, η' k * x = 0 := fun k x hx => by
          have hmem : (uS O D.K n).η ⟨_, hw⟩ k ∈ 𝔶 := hS₀ (Ideal.mem_sup_left (Ideal.mem_sup_left (η_mem_sols S₀ (fun h => by have h₀ := S₀.mem_primes.1 h; rw [hpl i] at h₀; exact hS₀' h₀) k)))
          have e := h𝔶 _ hmem x hx
          have e' := mul_mem_zero N hN (Ideal.Quotient.eq.1 (hη' k)) hx
          rw [sub_mul] at e'
          exact (sub_eq_zero.1 e').trans e
        have hkK : ∀ k, ∀ x ∈ twKer N l, ιT N l (η' k) * x = 0 := fun k x hx => ιT_mul_ker N l (hkill k) hx
        set φ' := frob (D.K.prime (v i))
        set τ' := tau (D.K.prime (v i))
        set Y := (groupLaw₂ t' (OnePlusKernelElement N N₀ l (z φ')) ((y i φ').map (ιT N l))).y
        have hY : ∀ a b, ιT N l ((y i φ').y a b) - Y a b ∈ twKer N l := fun a b =>
          Ideal.Quotient.eq.1 (congrFun₂ (congrArg El.y (modEm (z φ') ((y i φ').map (ιT N l))).symm) a b)
        obtain ⟨δ, hδ, hδe⟩ := span_chart N N₀ l t ht hsm (X φ') (y i φ')
          (resid_congr N hN _ _ _ (hy i φ' (hD i _ (frob_mem _))) (hres φ')) Y hY (z τ') hz.2
        refine ⟨fun k => ιT N l (η' k) + δ k, chart i m z hw (fun a ha => ?_) _ ?_, fun k => ?_, fun h => absurd hS h⟩
        · have := congrFun hbz a
          simp only [Pi.add_apply, Pi.sub_apply] at this
          rw [← this, hm' a ha]
        · show triangularAlgebraMul t' (OnePlusKernelElement N N₀ l (z τ')).y ((y i τ').map (ιT N l)).y = 1 + orderPolyShift t' (fun k => ιT N l (η' k) + δ k) Y
          have e0 : (OnePlusKernelElement N N₀ l (z τ')).y = 1 + (kε N l (κ N N₀ (z τ'))).y := rfl
          rw [e0, ch0, add_orderMul, one_orderMul, orderMul_add, orderMul_one,
            omul_orderPolyShift_eq_zero (ιT N l ∘ η') (kε N l (κ N N₀ (z τ'))).y _ (fun k a b => hkK k _ (εT_mem N l _)), add_zero, hδe,
            orderPolyShift_congr (ιT N l ∘ η') (twKer N l) hkK (y := ((y i φ').map (ιT N l)).y) (y' := Y) hY]
          rw [show orderPolyShift t' (fun k => ιT N l (η' k) + δ k) Y = orderPolyShift t' (ιT N l ∘ η') Y + orderPolyShift t' δ Y by
            simp [orderPolyShift, add_smul, Finset.sum_add_distrib]]
          exact add_assoc _ _ _
        · rw [add_sub_right_comm]; exact add_mem (hη0 k) (hδ k)
    · refine ⟨0, ?_, fun k => ?_, fun _ => rfl⟩
      · rw [hunr' _ ⟨w.place, fun h => hS (S.mem_primes.2 h), (isTau_tau hw).1.1.1⟩]
        simp [orderPolyShift]
      · rw [Pi.zero_apply, zero_sub]
        exact neg_mem (ιT_mem N l (hI _ (η_mem_sols S hS k)))
  have hW : ∀ w : WildPrime D.K, ∃ j : El n (TwistedSquareZeroRing N l), (∀ a : Dec w.1, groupLaw₂ t' (x' a) j = groupLaw₂ t' j ((Pc.c w a).map (ιT N l))) ∧
      j.map (Ideal.Quotient.mk (twKer N l)) = ((Pc.j w).map (ιT N l)).map (Ideal.Quotient.mk (twKer N l)) := by
    rintro ⟨w, hw⟩
    obtain ⟨i, a, haK, e⟩ := hv.surj _ (S.isLevel.pPlaces_subset hw)
    obtain rfl : D.K.prime (v i) = w := ((D.K.prime_eq_iff).2 ⟨a, haK, e⟩).symm.trans (D.K.prime_place w)
    obtain ⟨m, hm'⟩ := (hcond i).resolve_right fun h => h.1 hw
    refine ⟨groupLaw₂ t' (OnePlusKernelElement N N₀ l (-m)) ((Pc.j ⟨_, hw⟩).map (ιT N l)), fun a => ?_, modEm _ _⟩
    have ha : ((a : D.K.G) : 𝔾 p) ∈ (v i).D := hD i _ a.2
    rw [key i m 0 a ha (by simpa using hm' a ha)]
    simp only [Pi.zero_apply, Em_zero, one_groupMul, groupMul_assoc]
    rw [← groupMul_assoc t' (OnePlusKernelElement N N₀ l m), mul_Em_neg N N₀ l hN, one_groupMul, ← map_groupMul, ← map_groupMul, hwild i hw a]
  choose η hch hηK hη0 using hT
  choose j hfr hjK using hW
  let P : Sol D.K n (TwistedSquareZeroRing N l) := { Pc.map (ιT N l) with x := x', j := j, η := η }
  have hco : ∀ a, (Pc.map (ιT N l)).co a = ιT N l (g (Ser.X O a)) := fun a => by
    rw [Rep.sol_co_map, hPc, Rep.sol_co_map]
    exact congrArg _ (congrArg g (Rep.sol_co_of _ a))
  have hel {G G' : El n (TwistedSquareZeroRing N l)} (h : G.map (Ideal.Quotient.mk (twKer N l)) = G'.map (Ideal.Quotient.mk (twKer N l)))
      (a : ElementCoordinate n) : a.val G - a.val G' ∈ twKer N l := by
    rw [← Ideal.Quotient.eq, ← Rep.val_map, ← Rep.val_map, h]
  refine ⟨P, ⟨?_, hhom, hunr', hch, hη0, hfr⟩, fun a => hco (.loc a), fun a => ?_⟩
  · exact Rep.loc_map (ιT N l) (ArtinAllFieldsProofs.LiftOfKilledObstruction.loc_exact C g hl')
  · rw [← hco a]
    cases a with
    | loc a => simp [Sol.co, P]
    | x b a => exact hel (hxK b) a
    | η w k => exact hηK w k
    | j w a => exact hel (hjK w) a

end ArtinAllFieldsProofs.SquareZeroCorrection
