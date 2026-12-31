import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityWithLines.Frame
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.Main
namespace ArtinSoluble.L.Purity₂.PurityWithLines
open PreBlocks Matrix Lin GluingLines
variable {k Γ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] {N M A : Subgroup Γ} {B : Blocks k Γ} {Λ : Lines B} {T : Set B.S}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {x₀ : B.Pt} {p : ℕ} {s₀ : B.S}
  (t : B.Tower N ⊤ 1 F) (a : Λ.Aux p N M A)
include t a

omit [CharZero k] [IsAlgClosed k] in
theorem reach (L) (l : N ≤ L) (l' : L ≤ A) : Reach ⊤ L :=
  have := normal t
  have := (isForm_trivialCharacter t).finite
  a.pgroup.elim fun _ e => Relation.ReflTransGen.trans a.reach (reach_pgroup a.prime e l l')

variable (v : Λ.Visible N A (F ⊤ 1) (F N 1)) (i₀ : Inv (⊤ : Subgroup Γ) x₀) (ne : F N 1 x₀ ≠ 0)
include v i₀ ne

theorem exists_unique (st : Stab T) (sub : Λ.Q ⊆ T) (fr : Freezes M T (F N 1) x₀) (ga : B.Gaussian N 1 (T \ Λ.Q) (F N 1))
    (db : ∀ s ∈ T \ Λ.Q, ∀ s' ∈ T \ Λ.Q, Double N T (F N 1) x₀ s s') :
    ∃ G, B.Lifts N 1 T (F N 1) x₀ G ∧ Inv N G ∧ ∀ G', B.Lifts N 1 T (F N 1) x₀ G' → Inv N G' → B.Gauge N 1 T G G' := by
  have := normal t
  have := (isForm_trivialCharacter t).finite
  obtain ⟨s, q, s', q', no⟩ := v.two
  obtain ⟨n, ⟨I⟩⟩ := exists_index N q
  have : Nontrivial (Fin n) := ⟨I.π s, I.π s', fun e => no (orb_mono le_top (orb_subset (orb_symm ((I.iff s q _).2 e)) ((I.iff s' q' _).2 rfl)))⟩
  obtain ⟨_, _, _, C, hC⟩ := Coords.exists_basis (L := N) .one (T \ Λ.Q)
  have h := Frame.mk t st sub hC i₀ ne
  choose γ hτ hγ using h.exists_auto I
  have free := fun g (m : g ∈ A) q => h.freeAt (hτ g) (hγ g) m a.le a.leA fr (v.free _ (I.mem q))
  have sp := fun g (m : g ∈ A) q => h.splits (hτ g) (hγ g) m (a.le.trans a.leA) (reach t a) (free g m q)
  have live := fun q => (free 1 (one_mem _) q).exists_cross_ne_of_freeAt (h.ma I) I.self_fib
  obtain ⟨G, l, un⟩ := (h.mergeable I ga db).exists_unique live fun q q' d => by
    by_contra no
    obtain ⟨g, m, e⟩ := a.sep _ (I.mem q) _ (I.mem q') fun g m => by
      rw [← I.ρ_eq, ← I.ρ_eq]
      exact ⟨fun e => by_contra fun n => no ⟨γ g, .inr ⟨hτ g ▸ e, sp g m _ n⟩⟩, fun e => by_contra fun n => no ⟨γ g, .inl ⟨.inr (hτ g ▸ e), sp g m _ n⟩⟩⟩
    have e : I.ρ g q = q' := I.ρ_eq.2 (e ▸ mem_orb_self)
    exact no ⟨γ g, .inl ⟨.inl (hτ g ▸ e), sp g m _ (e.trans_ne d.symm)⟩⟩
  have ba := I.both_basis hC sub fun z => by
    obtain ⟨w, w', u, -, -, n⟩ := live (I.π s)
    have : ∀ u, I.sl u = 0 := fun u => by ext; simp [Index.sl, Lines.slope, z]
    simp only [chart, this] at n
    exact n (mul_comm _ _)
  obtain ⟨G, lG, iG, rfl⟩ := ba.exists_lifts (f := F N 1) (x := x₀) (M := G) fun W b => by
    obtain ⟨w, u, bl, rfl⟩ := (I.both_blk C).1 b
    simpa only [chart, I.both_pt, C.pt_zero, map_zero, add_zero, add_assoc] using l w u bl
  refine ⟨G, lG, iG, fun G' l' i' => ?_⟩
  obtain ⟨d, n, e⟩ := un ((I.both C).mat G') fun w u b => by
    simpa only [chart, I.both_pt, C.pt_zero, map_zero, add_zero, add_assoc] using (I.both C).lifts ba.mem l' ((I.both_blk C).2 ⟨w, u, b, rfl⟩)
  exact ba.gauge iG i' (fun s => .mk0 _ (n s)) e

theorem exists_symmetric (q : s₀ ∈ Λ.Q) (sub : ∀ s ∈ Λ.Q, B.Coupled M (F M 1) s₀ s)
    (blocks : ∀ T ⊆ Λ.Qᶜ, (∀ g : Γ, ∀ s ∈ T, g • s ∈ T) → (∀ s ∈ T, ∀ s' ∈ T, B.Coupled N (F N 1) s s') → B.Gaussian N 1 T (F N 1))
    (same : ∀ η, CharOf N M η → ∀ s s', B.Coupled M (F M η) s s' ↔ B.Coupled M (F M 1) s s') (hT : ∀ s ∈ T, B.Coupled M (F M 1) s₀ s) :
    ∃ G, B.Lifts N 1 T (F N 1) x₀ G ∧ B.Symmetric N T G := by
  have nN := normal t
  have nM := a.normalM
  have r := reach t a M a.le a.leA
  have fM := form t a.le r .one
  have pr : (N.relIndex M).Prime := a.index ▸ a.prime
  let U := {s | B.Coupled M (F M 1) s₀ s}
  have st : Stab U := fun g s ⟨x, y, y', hx, hy, hy', on, on', n⟩ => fM.trans (sub _ (Λ.smul_mem g _ q))
    ⟨_, _, _, inv_tr hx g, inv_tr hy g, inv_tr hy' g, on_tr on g, on_tr on' g, by
      have c := fun {x} (i : Inv M x) => (conj t nM a.le r g i).symm
      rw [mix, c hx, c (hx.add hy), c (hx.add hy'), c ((hx.add hy).add hy')] at n; exact n⟩
  have fr := freezes_of_not_coupled t a.le r (abelian_prime pr) st (fun η c s i s' n h => n (fM.trans i ((same η c s s').1 h))) (i₀.mono le_top) ne
  have db : ∀ s ∈ U \ Λ.Q, ∀ s' ∈ U \ Λ.Q, Double N U (F N 1) x₀ s s' := fun s i s' j =>
    double t a.le r pr st (i₀.mono le_top) ne fr i.1 j.1 (a.nonSplit s i.2) (a.nonSplit s' j.2) fun η c => (same η c s s').2 (fM.trans (Coupled.symm i.1) j.1)
  obtain ⟨G, l, iG, un⟩ := exists_unique t a v i₀ ne st sub fr
    (blocks _ (fun _ i => i.2) (fun g s i => ⟨st g s i.1, Stab.compl Λ.smul_mem g s i.2⟩) fun s i s' j => by
      obtain ⟨d, φ, φ', e, e', i, -, ok, -, mx⟩ := db s i s' j
      obtain ⟨a, b, a', b'⟩ := ok true
      exact ⟨_, _, _, (i₀.mono le_top).add i, a.inv_smul b, a'.inv_smul b', b.on.smul_left _, b'.on.smul_left _, (mx _ _).2 rfl⟩) db
  refine ⟨G, fun n s φ e ok => l n s φ e fun i => (ok i).imp_left (hT _), iG, fun g => ?_⟩
  obtain ⟨c, ic, h⟩ := un (fun s => (G (g • s)).compl₁₂ (.funLeft k _ (g⁻¹ • ·)) (.funLeft k _ (g⁻¹ • ·)))
    (fun n s φ e ok => by
      refine .trans ?_ (l n _ _ _ fun i => ⟨st g _ (ok i).1, row_tr (ok i).2.1 g, col_tr (ok i).2.2 g⟩)
      rw [← form_translate_of_invariant t g ((i₀.mono le_top).add (.sum fun i _ => (ok i).2.1.inv_smul (ok i).2.2))]
      exact congrArg _ (funext fun r => by simp [tr, i₀ g⁻¹ trivial r]))
    fun n i s => by simp only [iG.eq (orb_smul (s := s) g ⟨n, i, rfl⟩)]
  exact ⟨c, ic, fun s i s' j => h s (hT s i) s' (hT s' j)⟩

end ArtinSoluble.L.Purity₂.PurityWithLines
