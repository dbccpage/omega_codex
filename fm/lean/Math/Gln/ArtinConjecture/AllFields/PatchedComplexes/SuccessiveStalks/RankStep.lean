import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.TwoStalks
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.MeasurePair
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m N k : ℕ} {O A B R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing B] [CommRing R]
  {Pa : Patched E O} {Th : Theory E O} {j l : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} {e : ℕ → Bool}
variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c)
include H

theorem T_fib (le : j ≤ l) : a.T e (l + 1) ≤ fib a (l + 1) := by
  obtain ⟨L⟩ := nonempty_levelRaising H (SmoothCrossing.good_head (m := l + 1) H a · (by omega) (by omega))
  exact (L.T e).le.trans ((Ideal.map_mono (le_maximalIdeal ((L.good e).isCyc H.imports L.stalk).ne)).trans (low_fib a L.stalk.etale L.loc L.eq.symm))

theorem T_le (le : j ≤ l) {K : Ideal a.R} (iu : (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ K) (h : ∀ e, a.T₀ e (l + 2) ≤ K) (e) : a.T₀ e (l + 1) ≤ K := by
  refine sup_le ?_ (le_sup_right.trans (h e))
  obtain rfl | lt := le.eq_or_lt
  · obtain ⟨μ, -, -, -, r⟩ := a.exists_isRankStep_first_rank H e
    exact ((le_iff_le_and_add_ite_mem (x := σ.δ.map a.f) (r true) iu).1 (le_sup_left.trans (h _))).1
  · obtain ⟨μ, -, r⟩ := a.exists_isRankStep_subsequent H e lt
    exact ((le_iff_le_and_add_ite_mem (x := σ.δ.map a.f) (r true) iu).1 (le_sup_left.trans (h _))).1

theorem step (le : j ≤ l) {K K' 𝔟' X U : Ideal a.R} {𝔟 : Ideal (S.𝔸 O (l + 1))} (hU : (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) = U)
    (inv : Common.IsSheet (a.T₀ e (l + 1)) K (𝔟.map ((σ.δ.map a.f).pull (head S _ _))) X)
    (desc : ∀ L : SuccessiveStalkLevel Pa a.z (head S (l + 1) _) a.pt, K ≤ (K.comap L.ι).map L.ι ⊔ (tors O _).map (σ.δ.map a.f)) {ν : Iwasawa a.R S.LevelClassGroup}
    (ru : ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb l.succ x))) b (S.int ν) (a.T e (l + 1)) (a.T (Function.update e (l + 1) b) (l + 2)))
    (pair : Common.IsPair (fib a (l + 1)) (S.int ν 1) (S.int ν F.dε)) (tK : a.T₀ e (l + 1) ≤ K) (hT : ∀ e, a.T₀ e (l + 2) ≤ K') (hK : K ≤ K' ⊔ U)
    (agree : ∃ k : ℕ, 𝔟' ^ k * K' ≤ a.T₀ e (l + 2))
    (bd : ∀ P : Ideal a.R, P.IsPrime → (∀ u ∈ S.U, a.f (σ.δ.chr (head S (l + 2) _ fun _ => u)) - 1 ∈ P) → 𝔟' ≤ P → U ≤ P ∨ 𝔟.map ((σ.δ.map a.f).pull (head S _ _)) ≤ P) :
    ∃ X', Common.IsSheet (a.T₀ e (l + 2)) K' 𝔟' X' ∧ (p : a.R) ∉ X' ∧ ¬ U ≤ X' ∧ X' ⊔ U = X ⊔ U ⊔ Ideal.span {S.int ν 1, S.int ν F.dε} ∧ IsRegularLocalRing (a.R ⧸ X' ⊔ U) := by
  obtain ⟨cm, L, V, sm, hV⟩ := exists_two H a le e
  obtain ⟨W, sw, hW⟩ := L.smooth (by omega)
  have eK : K = W ⊔ (K.comap L.ι).map L.ι := by
    obtain ⟨x, y⟩ := sup_le_iff.1 (hW.le.trans (le_sup_right.trans tK))
    exact le_antisymm ((desc L).trans (sup_le le_sup_right (hW.ge.trans (sup_le_sup_left (Ideal.map_mono (Ideal.le_comap_of_map_le y)) _)))) (sup_le x Ideal.map_comap_le)
  rw [eK, L.T₀ hW, L.eq, Sheet.map_pt 𝔟] at inv
  obtain ⟨X, sh, rfl⟩ := sheet_down sw inv
  have up {I : Ideal L.A} (h : (tors O _).map (base L.y) ≤ I) : W ⊔ I.map L.ι ⊔ U = V ⊔ I.map L.ι := by
    rw [← sup_of_le_right h, Ideal.map_sup, ← sup_assoc, ← sup_assoc, hV, hW, hU, sup_comm, sup_assoc]
  replace pair := pair_mono pair (sup_le (le_sup_left.trans (hV.le.trans (sup_le (map_IU_le_fib a (by simpa using le)) (tors_fib a)))) (low_fib a L.stalk.etale L.loc L.eq.symm))
  have r := ru (e (l + 1))
  rw [Function.update_eq_self] at r
  obtain ⟨u, un, cut⟩ := exists_isUnit_and_sup_span_chr_eq (x := σ.δ.map a.f) r
  obtain ⟨reg, ann⟩ := SmoothCrossing.circ_all H a le r
  obtain ⟨γ, ann, eγ⟩ := ann u u.2 un
  have t1 : a.f (σ.u l.succ u) = ((σ.δ.map a.f).chr (S.emb l.succ u) : a.R) - 1 := by rw [Spot.u, map_sub, map_one]; rfl
  rw [← t1, hU, ← ite_zero_mul] at cut
  replace t1 : a.f (σ.u l.succ u) ∈ U := by rw [t1, ← hU]; exact u_mem u
  generalize a.f (σ.u l.succ u) = t at t1 cut ann eγ
  generalize (if e (l + 1) = true then (F.q : a.R) else 0) = d at cut
  replace cut : a.T₀ e (l + 2) ⊔ .span {t} = a.T₀ e (l + 1) ⊔ U ⊔ .span {S.int ν 1 + d * S.int ν F.dε} := by
    rw [At.T₀, At.T₀, sup_right_comm, cut, sup_right_comm, sup_right_comm _ U]
  have ht {I : Ideal a.R} (le : a.T₀ e (l + 2) ≤ I) : I ⊔ .span {t} = I ⊔ U :=
    le_antisymm (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 t1) _) (sup_le le_sup_left ((le_sup_of_le_left le_sup_right).trans (cut.ge.trans (sup_le_sup_right le _))))
  rw [L.T₀ hW, up le_sup_right, sup_right_comm V] at cut
  refine (sh.step sm (pair.add_mul d) (q := F.q) cut ?_ cm ?_ (Ideal.map_comap_le.trans (hK.trans (ht (hT e)).ge)) ?_ agree fun P Q pr _ h le' n _ hb =>
    (Ideal.map_map _ _).le.trans <| (congrArg (𝔟.map ·) L.eq).ge.trans <|
      ((bd P pr (fun u m => h (Ideal.mem_sup_left (SmoothCrossing.central H a e (by omega) (by omega) u m))) hb).resolve_left fun k => n (k t1)).trans le').imp fun X' ⟨s, n, eq⟩ => ?_
  · rw [show (a.T₀ e (l + 2)).colon {t} = a.T₀ e (l + 2) ⊔ .span {γ} from Ideal.ext fun z => by rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact ann z, sup_right_comm]
    simpa only [Ideal.span_insert, ← sup_assoc] using eγ
  · obtain ⟨k, -, e⟩ := F.q_spec
    rw [e, Nat.cast_pow]
    clear e
    induction k with
    | zero => simp
    | succ n ih => exact fun r k => reg r (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  · have k (b) := ((le_iff_le_and_add_ite_mem (x := σ.δ.map a.f) (K := K' ⊔ U) (ru b) (hU.le.trans le_sup_right)).1 (le_sup_of_le_left (le_sup_left.trans (hT _)))).2
    rw [ht (hT e)]; simpa using Ideal.sub_mem _ (k true) (k false)
  rw [ht s.le, span_add] at eq
  refine ⟨s, fun m => (Common.isPrime_of_regular s.regular).one_notMem ?_, fun k => n (k t1), by rw [eq, up (le_sup_right.trans sh.le)], by rw [eq, sup_right_comm]; exact (smooth_sup_span_pair sm pair).regular sh.regular⟩
  exact s.mem_iff.2 ((s.mem_iff.1 m).imp fun k h b m => reg _ (by rw [mul_one, mul_comm]; exact h b m))

variable {a} {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {r : a.R →+* a.R}

theorem subsequent_rank_step_regular (h : SmoothCrossing.Refl a v i ρ r) (lt : j < l) {X} (inv : SmoothCrossing.Inv a r e (l + 1) X) (agree : ∃ k : ℕ, a.bdry (l + 2) ^ k * SmoothCrossing.all a r (l + 2) ≤ a.T₀ e (l + 2)) :
    ∃ X' ν, SmoothCrossing.Inv a r e (l + 2) X' ∧ (p : a.R) ∉ X' ∧ ¬ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ≤ X' ∧ a.IsNextZetaMeasure e l ν ∧
      X' ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) = X ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε} ∧
      IsRegularLocalRing (a.R ⧸ X' ⊔ (S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f)) := by
  obtain ⟨ν, la, ru⟩ := a.exists_isRankStep_subsequent H e lt
  have al (m e) : a.T₀ e m ≤ SmoothCrossing.all a r m ∧ (a.T₀ e m).map r ≤ SmoothCrossing.all a r m := sup_le_iff.1 (le_iSup (fun e => a.T₀ e m ⊔ (a.T₀ e m).map r) e)
  refine (step H a lt.le rfl inv (fun L => iSup_le fun e => sup_le (L.desc (al _ e).1) ?_) ru (isPair_fib_of_isLater a lt la (T_fib H a lt.le)) (al _ e).1 (fun e => (al _ e).1)
    (iSup_le fun e => sup_le (T_le H a lt.le le_sup_right (fun e => le_sup_of_le_left (al _ e).1) e) (Ideal.map_le_of_le_comap <|
      T_le H a lt.le ((map_parameterIdeal_le_comap_reflection h lt).trans (Ideal.comap_mono le_sup_right)) (fun e => Ideal.le_comap_of_map_le (le_sup_of_le_left (al _ e).2)) e)) agree
    fun P => h.map_parameterIdeal_succ_le_or_boundary_le lt).imp fun X' k => ⟨ν, k.1, k.2.1, k.2.2.1, la, k.2.2.2⟩
  obtain ⟨s, hs⟩ := refl_down h lt L
  have := (al (l + 1) e).2
  rw [At.T₀, Ideal.map_sup, At.T, L.T, Ideal.map_map, ← hs, ← Ideal.map_map s] at this ⊢
  exact sup_le_sup (Ideal.map_mono (Ideal.le_comap_of_map_le (le_sup_left.trans this))) (refl_tors h)

end ArtinAllFields.CyclicPatchedModules.SuccessiveStalks
