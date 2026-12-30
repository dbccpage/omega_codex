import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Triangles
namespace ArtinSoluble.R.Glue
open ArtinSoluble.Cech
variable {R P G : Type} [CommRing R] [Group G] {u : R} {f : Fin 5 → R} {F : Frame G} {Pr : Probing F.ι}

structure RingHyp {S : Type} [CommRing S] (p : ℕ) (v : S) : Prop where
  complete : IsAdicComplete (.span {v}) S
  dvd : v ∣ p
  regular : ∀ x, v * x = 0 → x = 0
  nat : ∀ n : ℕ, n ≠ 0 → ∃ (e : ℕ) (h : S), n = v ^ e * h ∧ ∀ x, v ∣ h * x → v ∣ x

structure Family.Hyp (D : Family P G Pr.Stage u f) (p : ℕ) : Prop where
  N_eq : ∀ a, D.N a = F.grp a.L
  Q_eq : ∀ a b, a.Q = b.Q → D.Q a = D.Q b
  normal : ∀ L, (F.grp L).Normal
  exists_bot : ∀ L, ∃ B, F.Bot B L
  bot_le : ∀ {B L}, F.Bot B L → B ≤ L
  bot_bot : ∀ {B L}, F.Bot B L → F.Bot B B
  pow_mem : ∀ {B L}, F.Bot B L → ∀ g ∈ F.grp B, ∃ k : ℕ, g ^ p ^ k ∈ F.grp L
  split : ∀ w a {B}, F.Bot B a.L → ∀ I, (D.W w).SplitOn (F.grp B) (D.N a) ((D.datum w a).faceIndexUnion I) (mon f I)

structure Family.Models (D : Family P G Pr.Stage u f) (S : Type) [CommRing S] [Algebra R S] : Prop where
  sys : ∀ w (a : Pr.Stage), F.Bot a.L a.L → HasModel (algebraMap R S u) (w ≠ none) ((D.datum w a).cx (.bar u f S))
  Y : ∀ t (a : Pr.Stage), F.Bot a.L a.L → HasModel (algebraMap R S u) False (cech ((D.inc (.bar u f S) t).coker.obj a))

end ArtinSoluble.R.Glue
