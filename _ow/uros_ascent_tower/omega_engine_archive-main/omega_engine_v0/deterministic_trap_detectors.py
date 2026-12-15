from typing import List

def ngrams(text: str, n: int) -> List[str]:
    words = text.split()
    return [" ".join(words[i:i+n]) for i in range(len(words)-n+1)]

def jaccard_similarity(set1: set, set2: set) -> float:
    if not set1 or not set2:
        return 0.0
    intersection = len(set1.intersection(set2))
    union = len(set1.union(set2))
    return float(intersection) / float(union)

class DeterministicTrapDetectors:
    """
    Deterministic implementations for Trap Detectors as requested by Red Team KILL-001.
    No LLM delegation. Strict deterministic boundaries.
    """
    def __init__(self, textbook_corpus_texts: List[str] | None = None):
        self.textbook_corpus_texts = textbook_corpus_texts or []

    def check_textbook_regression(self, new_text: str) -> bool:
        """
        Detect by tracking string similarity against a reference corpus. 
        High similarity to known textbooks -> flag.
        """
        if not self.textbook_corpus_texts:
            return False
        
        new_ngrams = set(ngrams(new_text.lower(), 4))
        for ref_text in self.textbook_corpus_texts:
            ref_ngrams = set(ngrams(ref_text.lower(), 4))
            similarity = jaccard_similarity(new_ngrams, ref_ngrams)
            if similarity > 0.6:  # Threshold for similarity
                return True
        return False

    def check_conceptual_attractor_loop(self, round_n_text: str, round_n_minus_2_text: str) -> bool:
        """
        Detect by tracking the n-gram overlap between consecutive rounds.
        If round N and round N-2 share >60% of their 4-grams, you're looping.
        """
        ngrams_n = set(ngrams(round_n_text.lower(), 4))
        ngrams_n_minus_2 = set(ngrams(round_n_minus_2_text.lower(), 4))
        
        if not ngrams_n or not ngrams_n_minus_2:
            return False
            
        similarity = jaccard_similarity(ngrams_n, ngrams_n_minus_2)
        if similarity > 0.6:
            return True
        return False

    def check_elegant_nonsense(self, text: str) -> bool:
        """
        Detect by checking whether the output contains any concrete numerical prediction, 
        test case, or falsifiable claim. No numbers + high "beauty" language = flag.
        """
        has_digits = any(char.isdigit() for char in text)
        beauty_words = {"beautiful", "elegant", "profound", "unified", "transcendent", "harmony", "symmetrical", "unification"}
        
        text_lower = text.lower()
        has_beauty = any(word in text_lower for word in beauty_words)
        
        if (not has_digits) and has_beauty:
            return True
        return False
