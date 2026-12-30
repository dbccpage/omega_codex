import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Staircases.Alternating
namespace ArtinSoluble.L.Op.AcyclicCarriers
open Z.K

theorem free_of_injective {ι S : Type} [AddCommGroup S] (f : S →ₗ[ℤ] ι →₀ ℤ) (inj : Function.Injective f) : Module.Free ℤ S := by
  obtain ⟨_, _⟩ := exists_wellOrder ι
  have : ∀ i, ∃ b, (∀ j > i, f b j = 0) ∧ ∀ x, (∀ j > i, f x j = 0) → f b i ∣ f x i := fun i => by
    let J : Ideal ℤ := (⨅ j > i, (Finsupp.lapply j ∘ₗ f).ker).map (Finsupp.lapply i ∘ₗ f)
    obtain ⟨b, m, e : f b i = _⟩ := Submodule.IsPrincipal.generator_mem J
    exact ⟨b, by simpa using m, fun x h => e ▸ (Submodule.IsPrincipal.mem_iff_generator_dvd J).1 ⟨x, by simpa using h, rfl⟩⟩
  choose b z dv using this
  refine .of_basis (.mk (v := fun i : {i // f (b i) i ≠ 0} => b i) (linearIndependent_iff.2 fun l e => by_contra fun n => ?_) ?_)
  · obtain ⟨i, m, mx⟩ := l.support.exists_max_image id (Finsupp.support_nonempty_iff.2 n)
    have := DFunLike.congr_fun (congrArg f e) i.1
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.finset_sum_apply,
      Finset.sum_eq_single_of_mem i m fun j k ne => by simp [z j i ((mx j k).lt_of_ne ne)]] at this
    simp [i.2, Finsupp.mem_support_iff.1 m] at this
  rintro x -
  obtain ⟨t, ht⟩ : ∃ t : WithTop ι, ∀ j : ι, t ≤ j → f x j = 0 := ⟨⊤, by simp⟩
  induction t using WellFoundedLT.induction generalizing x with | _ t ih
  rcases eq_or_ne x 0 with rfl | n
  · exact zero_mem _
  obtain ⟨i, m, mx⟩ := (f x).support.exists_max_image id (Finsupp.support_nonempty_iff.2 ((map_ne_zero_iff f inj).2 n))
  have x0 : ∀ j > i, f x j = 0 := fun j l => Finsupp.notMem_support_iff.1 fun m => (mx j m).not_gt l
  obtain ⟨c, e⟩ := dv i x x0
  rw [Finsupp.mem_support_iff] at m
  rw [← sub_add_cancel x (c • b i)]
  refine add_mem (ih i (not_le.1 (mt (ht i) m)) fun j l => ?_) (Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨i, left_ne_zero_of_mul (e ▸ m)⟩, rfl⟩))
  rcases (WithTop.coe_le_coe.1 l).eq_or_lt with rfl | l
  exacts [by simp [e, mul_comm], by simp [x0 j l, z i j l]]

theorem free_bounded {V : Type} (S : AddSubgroup (V → ℤ)) (h : ∀ φ ∈ S, (Set.range φ).Finite) : Module.Free ℤ S := by
  have : Module.Free ℤ (LocallyConstant (Ultrafilter V) ℤ) := LocallyConstant.freeOfProfinite (.of (Ultrafilter V))
  have : ∀ (φ : S) (u : Ultrafilter V), ∃ n, ∀ᶠ v in u, φ.1 v = n := fun φ u =>
    ((Ultrafilter.eventually_exists_mem_iff (f := u) (P := fun n v => φ.1 v = n) (h φ φ.2)).1 (.of_forall fun v => ⟨_, ⟨v, rfl⟩, rfl⟩)).imp fun _ => And.right
  choose l hl using this
  have un : ∀ {φ : S} {u : Ultrafilter V} {n}, (∀ᶠ v in u, φ.1 v = n) → l φ u = n := fun k => ((hl _ _).and k).exists.elim fun _ e => e.1.symm.trans e.2
  let F : S →+ LocallyConstant (Ultrafilter V) ℤ := .mk' (fun φ => ⟨l φ, (IsLocallyConstant.iff_exists_open _).2 fun u =>
    ⟨_, ultrafilter_isOpen_basic {v | φ.1 v = l φ u}, hl φ u, fun _ m => un m⟩⟩) fun a b =>
      LocallyConstant.ext fun u => un (((hl a u).and (hl b u)).mono fun _ e => congrArg₂ (· + ·) e.1 e.2)
  exact free_of_injective ((Module.Free.chooseBasis ℤ _).repr.toLinearMap ∘ₗ F.toIntLinearMap) fun a b e => Subtype.ext <| funext fun v =>
    Eq.trans (hl a (pure v)) ((DFunLike.congr_fun ((Module.Free.chooseBasis ℤ _).repr.injective e) (pure v)).trans (Eq.symm (hl b (pure v))))

variable {I M N Γ : Type} [AddCommGroup M] [AddCommGroup N] [Group Γ] [MulAction Γ I]

structure Fills (G : AddSubgroup M) (C Z : AddSubgroup N) (d : N →+ N) (X : Prop) (y : M → N) (φ : M) (x : N) : Prop where
  add : ∀ ψ ∈ G, y (φ + ψ) = y φ + y ψ
  mem : y φ ∈ C
  zero : X → y φ = 0
  eq : x - d (y φ) ∈ Z

theorem homotopy {G : List I → AddSubgroup M} {C : List I → AddSubgroup N} {Z : AddSubgroup N} {X : Set I} {sg : List I → M → N} {d : N →+ N}
    (fr : ∀ t, Module.Free ℤ (G t)) (mo : ∀ t s, t ⊆ s → G s ≤ G t ∧ C t ≤ C s) (add : ∀ t, ∀ φ ∈ G t, ∀ ψ ∈ G t, sg t (φ + ψ) = sg t φ + sg t ψ)
    (hs : ∀ t, ∀ φ ∈ G t, sg t φ ∈ C t ∧ d (sg t φ) = cob (sg · φ) t ∧ ((∀ i ∈ t, i ∈ X) → sg t φ ∈ Z)) (dd : ∀ x, d (d x) = 0) (dZ : ∀ x ∈ Z, d x ∈ Z)
    (ex : ∀ t, ∀ x ∈ C t, d x ∈ Z → ∃ y ∈ C t, x - d y ∈ Z) (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (stable : ∀ γ : Γ, ∀ i ∈ X, γ • i ∈ X)
    (a : Γ → N →+ N) (r : Γ → M →+ M) (am : ∀ γ δ x, a (γ * δ) x = a γ (a δ x)) (rm : ∀ γ δ φ, r (γ * δ) φ = r δ (r γ φ)) (ad : ∀ γ x, d (a γ x) = a γ (d x))
    (aZ : ∀ γ, ∀ x ∈ Z, a γ x ∈ Z) (aC : ∀ γ t, ∀ x ∈ C t, a γ x ∈ C (t.map (γ • ·)))
    (aG : ∀ (γ : Γ) (t : List I), ∀ φ ∈ G (t.map (γ • ·)), r γ φ ∈ G t ∧ sg (t.map (γ • ·)) φ = a γ (sg t (r γ φ))) :
    ∃ H : List I → M → N, (∀ γ t φ, H (t.map (γ • ·)) φ = a γ (H t (r γ φ))) ∧
      ∀ t, ∀ φ ∈ G t, Fills (G t) (C t) Z d (∀ i ∈ t, i ∈ X) (H t) φ (sg t φ - cob (H · φ) t) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : I → Γ, ∀ γ i, β (γ • i) = γ * β i := by
    choose b hb using fun i : I => MulAction.mem_orbit_iff.1 (Quotient.mk_out (s := MulAction.orbitRel Γ I) i)
    refine ⟨fun i => (b i)⁻¹, fun γ i => ?_⟩
    have := inv_mul_eq_one.1 (free ((b i)⁻¹ * (b (γ • i) * γ)) i (by rw [mul_smul, mul_smul, inv_smul_eq_iff, hb, hb]; exact congrArg _ (Quotient.sound ⟨γ, rfl⟩)))
    simp [this]
  let Eqv := fun H : List I → M → N => ∀ γ t φ, H (t.map (γ • ·)) φ = a γ (H t (r γ φ))
  let Ok := fun (H : List I → M → N) t y => ∀ φ ∈ G t, Fills (G t) (C t) Z d (∀ i ∈ t, i ∈ X) y φ (sg t φ - cob (H · φ) t)
  have tr : ∀ {H t y}, Eqv H → Ok H t y → ∀ γ, Ok H (t.map (γ • ·)) fun φ => a γ (y (r γ φ)) := fun {H t y} e k γ φ g => by
    have k := k _ (aG γ t φ g).1
    refine ⟨fun ψ m => by rw [map_add, k.add _ (aG γ t ψ m).1, map_add], aC γ t _ k.mem, fun x => ?_, ?_⟩
    · rw [k.zero fun i m => by simpa using stable γ⁻¹ _ (List.forall_mem_map.1 x i m), map_zero]
    · simpa only [(aG γ t φ g).2, cob_map, e γ, ad, map_sub, map_cob] using aZ γ _ k.eq
  have inX : ∀ H t, (∀ i ∈ t, i ∈ X) → (∀ φ ∈ G t, cob (H · φ) t = 0) → Ok H t 0 := fun H t x z φ g => ⟨by simp, zero_mem _, fun _ => rfl, by simpa [z φ g] using (hs t φ g).2.2 x⟩
  have step : ∀ H₀ H s, (∀ t ⊆ s, t.length + 1 = s.length → Ok H₀ t (H t)) → ∃ y, Ok H s y := fun H₀ H s k => by
    replace k := fun (φ : G s) t u l => k t u l φ ((mo t s u).1 φ.2)
    by_cases x : ∀ i ∈ s, i ∈ X
    · exact ⟨0, inX H s x fun φ g => (cob_congr fun t u l => (k ⟨φ, g⟩ t u l).zero fun i m => x i (u m)).trans cob_zero⟩
    obtain ⟨y, hy⟩ := ArtinSoluble.C.Zeta.EisensteinKronecker.StaircaseComplexes.lift (ArtinSoluble.C.Zeta.EisensteinKronecker.StaircaseComplexes.rel d Z (C s)) (.mk' (fun φ : G s => sg s φ - cob (H · φ) s) fun φ ψ => by
      rw [AddSubgroup.coe_add, add s _ φ.2 _ ψ.2, cob_congr fun t u l => (k φ t u l).add ψ ((mo t s u).1 ψ.2), cob_add, sub_add_sub_comm]) fun φ =>
        (ex s (sg s φ - cob (H · φ) s) (sub_mem (hs s φ φ.2).1 (cob_mem fun t u l => (mo t s u).2 (k φ t u l).mem)) (by
          have := cob_mem fun t u l => (k φ t u l).eq
          rwa [cob_sub, cob_sub, cob_cob, sub_zero, ← map_cob, ← (hs s φ φ.2).2.1, ← map_sub] at this)).imp fun y h => ⟨h.1, Z.sub_mem_comm_iff.1 h.2⟩
    obtain ⟨Y, e⟩ : ∃ Y : M → N, ∀ φ g, Y φ = y ⟨φ, g⟩ := ⟨fun φ => if g : φ ∈ G s then y ⟨φ, g⟩ else 0, fun _ g => dif_pos g⟩
    refine ⟨Y, fun φ g => ⟨fun ψ m => ?_, ?_, fun k => (x k).elim, ?_⟩⟩ <;> rw [e φ g]
    exacts [by rw [e ψ m, e _ (add_mem g m), ← map_add]; rfl, (hy _).1, Z.sub_mem_comm_iff.1 (hy ⟨φ, g⟩).2]
  let nx : (List I → M → N) → List I → M → N := fun H t => t.head?.elim 0 fun i φ => a (β i) (Classical.epsilon (Ok H (t.map ((β i)⁻¹ • ·))) (r (β i) φ))
  let H : ℕ → List I → M → N := fun n => n.rec 0 fun _ => nx
  have eq : ∀ n, Eqv (H n) := by
    rintro (_ | n) γ (_ | ⟨i, t⟩) φ
    iterate 3 exact (map_zero (a γ)).symm
    change nx (H n) _ _ = a γ (nx (H n) _ _)
    simp [nx, hβ, am, rm, Function.comp_def, mul_smul]
  have ok : ∀ n t, t.length = n → Ok (H (n - 1)) t (H n t) := fun n => by
    induction n with
    | zero => intro t l; rw [List.length_eq_zero_iff.1 l]; exact inX _ _ (by simp) fun _ _ => rfl
    | succ n ih =>
      rintro (_ | ⟨i, s⟩) l
      · cases l
      have := tr (eq n) (Classical.epsilon_spec (step _ (H n) ((i :: s).map ((β i)⁻¹ • ·)) fun t _ k => ih t (by rw [List.length_map] at k; omega))) (β i)
      rwa [show ((i :: s).map ((β i)⁻¹ • ·)).map (β i • ·) = i :: s by simp [Function.comp_def]] at this
  refine ⟨fun t => H t.length t, fun γ t φ => by simp only [List.length_map]; exact eq _ γ t φ, fun s φ g => ?_⟩
  rw [cob_congr (c' := (H (s.length - 1) · φ)) fun t _ l => by rw [← l]; rfl]
  exact ok _ s rfl φ g

end ArtinSoluble.L.Op.AcyclicCarriers
